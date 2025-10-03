import sys
import json
from collections import namedtuple
import cfg
from form_blocks import form_blocks

# A single dataflow analysis consists of these parts:
# - forward: True for forward, False for backward.
# - init: An initial value (bottom or top of the lattice).
# - merge: Take a list of values and produce a single value.
# - transfer: The transfer function.
Analysis = namedtuple("Analysis", ["forward", "init", "merge", "transfer"])


def union(sets):
    out = set()
    for s in sets:
        out.update(s)
    return out


def df_worklist(blocks, analysis):
    """The worklist algorithm for iterating a data flow analysis to a
    fixed point.
    """
    preds, succs = cfg.edges(blocks)

    # Switch between directions.
    if analysis.forward:
        first_block = list(blocks.keys())[0]  # Entry.
        in_edges = preds
        out_edges = succs
    else:
        first_block = list(blocks.keys())[-1]  # Exit.
        in_edges = succs
        out_edges = preds

    # Initialize.
    in_ = {first_block: analysis.init}
    out = {node: analysis.init for node in blocks}

    # Iterate.
    worklist = list(blocks.keys())
    while worklist:
        node = worklist.pop(0)

        inval = analysis.merge(list(out[n] for n in in_edges[node]))
        in_[node] = inval

        outval = analysis.transfer(blocks[node], inval, node)

        if outval != out[node]:
            out[node] = outval
            worklist += out_edges[node]

    if analysis.forward:
        return in_, out
    else:
        return out, in_


def fmt(val):
    """Guess a good way to format a data flow value. (Works for sets and
    dicts, at least.)
    """
    if isinstance(val, set):
        if val:
            # Use string key to sort sets containing tuples
            return ", ".join(str(v) for v in sorted(val, key=str))
        else:
            return "∅"
    elif isinstance(val, dict):
        if val:
            return ", ".join("{}: {}".format(k, v) for k, v in sorted(val.items()))
        else:
            return "∅"
    else:
        return str(val)


def run_df(bril, analysis):
    for func in bril["functions"]:
        # Form the CFG.
        blocks = cfg.block_map(form_blocks(func["instrs"]))
        cfg.add_terminators(blocks)

        in_, out = df_worklist(blocks, analysis)
        for block in blocks:
            print("{}:".format(block))
            print("  in: ", fmt(in_[block]))
            print("  out:", fmt(out[block]))


def gen(block):
    """Variables that are written in the block."""
    return {i["dest"] for i in block if "dest" in i}


def use(block):
    """Variables that are read before they are written in the block."""
    defined = set()  # Locally defined.
    used = set()
    for i in block:
        used.update(v for v in i.get("args", []) if v not in defined)
        if "dest" in i:
            defined.add(i["dest"])
    return used


def cprop_transfer(block, in_vals):
    out_vals = dict(in_vals)
    for instr in block:
        if "dest" in instr:
            if instr["op"] == "const":
                out_vals[instr["dest"]] = instr["value"]
            else:
                out_vals[instr["dest"]] = "?"
    return out_vals


def cprop_merge(vals_list):
    out_vals = {}
    for vals in vals_list:
        for name, val in vals.items():
            if val == "?":
                out_vals[name] = "?"
            else:
                if name in out_vals:
                    if out_vals[name] != val:
                        out_vals[name] = "?"
                else:
                    out_vals[name] = val
    return out_vals


# reaching helpers

def rd_gen(block, block_name):
    # generate set of reaching definitions from the block
    return {(i["dest"], block_name) for i in block if "dest" in i}


def rd_kill(block, all_defs):
    # kill all definitions of variables redefined in the block
    defined_vars = {instr["dest"] for instr in block if "dest" in instr}
    killed = {d for d in all_defs if d[0] in defined_vars}
    return killed


def rd_transfer(block, in_vals, all_defs, block_name):
    gen_set = rd_gen(block, block_name)
    kill_set = rd_kill(block, all_defs)
    return (in_vals - kill_set) | gen_set



# available helpers

def ae_gen(block):
    # generate expressions computed in the block
    gen_set = set()
    for instr in block:
        if "op" in instr and "args" in instr and "dest" in instr:
            gen_set.add((instr["op"], tuple(instr["args"])))
    return gen_set


def ae_kill(block, all_exprs):
    # kill all expressions that use variables redefined in the block
    defined_vars = {instr["dest"] for instr in block if "dest" in instr}
    killed = set()
    for expr in all_exprs:
        _, args = expr
        if any(v in defined_vars for v in args):
            killed.add(expr)
    return killed


def ae_transfer(block, in_vals, all_exprs):
    gen_set = ae_gen(block)
    kill_set = ae_kill(block, all_exprs)
    return (in_vals - kill_set) | gen_set


ANALYSES = {
    # A really really basic analysis that just accumulates all the
    # currently-defined variables.
    "defined": Analysis(
        True,
        init=set(),
        merge=union,
        transfer=lambda block, in_, block_name=None: in_.union(gen(block)),
    ),
    # Live variable analysis: the variables that are both defined at a
    # given point and might be read along some path in the future.
    "live": Analysis(
        False,
        init=set(),
        merge=union,
        transfer=lambda block, out, block_name=None: use(block).union(out - gen(block)),
    ),
    # A simple constant propagation pass.
    "cprop": Analysis(
        True,
        init={},
        merge=cprop_merge,
        transfer=cprop_transfer,
    ),
    # reaching definitions analysis
    "reaching": Analysis(
        True,
        init=set(),
        merge=union,
        transfer=lambda block, in_, block_name=None: rd_transfer(
            block,
            in_,
            {(i["dest"], block_name) for i in block if "dest" in i},
            block_name
        ),
    ),
    # available expressions analysis
    "available": Analysis(
        True,
        init=set(),
        merge=lambda vals: set.intersection(*vals) if vals else set(),
        transfer=lambda block, in_, block_name=None: ae_transfer(
            block,
            in_,
            {(i["op"], tuple(i["args"])) for i in block if "op" in i and "args" in i and "dest" in i}
        ),
    ),
}


if __name__ == "__main__":
    bril = json.load(sys.stdin)
    run_df(bril, ANALYSES[sys.argv[1]])
