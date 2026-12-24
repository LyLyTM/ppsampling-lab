"""Benchmark tables for ppsampling-lab.  Run: python3 -m benchmarks.bench"""

import time
from fractions import Fraction
from itertools import product

from ppsamplinglab.core import (
    REL, REL_NAME, census, chain_instance, compose, consistency_census,
    gadget_size, longest_strict_chain, min_sample_size,
    named_relation_polymorphisms, polymorphism_census, prob_random_map_ok,
    sign_relations_definable,
)


def table(title):
    print("\n== %s ==" % title)


def main():
    t0 = time.time()

    table("1. Sign-relation composition (row o column)")
    names = ["lt", "le", "eq", "ne", "ge", "gt", "any"]
    print("      " + " ".join("%5s" % n for n in names))
    for a in names:
        print("%5s " % a + " ".join(
            "%5s" % REL_NAME[compose(REL[a], REL[b])] for b in names))

    table("2. Sampling census n=3, pair relations in {lt,le,eq,ne,ge,gt}")
    c = census(3, [REL[k] for k in ("lt", "le", "eq", "ne", "ge", "gt")])
    print("instances=%d  Q-sat=%d" % (c["total"], c["q_sat"]))
    for m in range(1, 4):
        print("  sample m=%d: sat=%d  completeness=%s  false+=%d"
              % (m, c["sample_sat"][m],
                 Fraction(c["sample_sat"][m], c["q_sat"]),
                 c["false_positive"][m]))
    print("  min-sample histogram:", dict(sorted(c["min_hist"].items())))

    table("3. Sampling census n=4, pair relations in {lt,le,eq,ne}")
    c = census(4, [REL[k] for k in ("lt", "le", "eq", "ne")])
    print("instances=%d  Q-sat=%d" % (c["total"], c["q_sat"]))
    for m in range(1, 5):
        print("  sample m=%d: sat=%d  completeness=%.4f  false+=%d"
              % (m, c["sample_sat"][m],
                 c["sample_sat"][m] / c["q_sat"], c["false_positive"][m]))
    print("  min-sample histogram:", dict(sorted(c["min_hist"].items())))

    table("4. Worst-case families: minimum sample size")
    for n in range(2, 7):
        anti = {(i, j): REL["ne"] for i in range(n) for j in range(i + 1, n)}
        print("  n=%d strict-chain=%d weak-chain=%d antichain(!=)=%d"
              % (n, min_sample_size(n, chain_instance(n, True)),
                 min_sample_size(n, chain_instance(n, False)),
                 min_sample_size(n, anti)))

    table("5. Min sample = longest strict chain + 1 (family lt/le/eq/ge/gt)")
    pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    choices = [REL[k] for k in ("lt", "le", "eq", "ge", "gt")]
    total = sat = mismatch = 0
    for combo in product(choices, repeat=len(pairs)):
        con = dict(zip(pairs, combo))
        total += 1
        sat += min_sample_size(4, con) is not None
        mismatch += longest_strict_chain(4, con) != min_sample_size(4, con)
    print("  n=4 instances=%d sat=%d formula mismatches=%d"
          % (total, sat, mismatch))

    table("6. Random map into the sample already satisfies the instance")
    for kind in ("chain", "weak", "antichain"):
        row = []
        for n, m in ((3, 3), (4, 4), (4, 8), (5, 5), (5, 10)):
            p = prob_random_map_ok(kind, n, m)
            row.append("n=%d,m=%d:%s~%.4f" % (n, m, p, float(p)))
        print("  %-9s %s" % (kind, "  ".join(row)))

    table("7. Bounded pp-definability (<=1 aux var, <=3 atoms), domain 3")
    for basis in (["le"], ["lt"], ["ne"], ["le", "ne"], ["lt", "eq"]):
        r = sign_relations_definable(basis, 3)
        got = [k for k in ("lt", "le", "eq", "ne", "ge", "gt", "any", "empty")
               if r[k]]
        print("  basis %-10s defines %s" % ("+".join(basis), got))
    r = sign_relations_definable(["lt"], 3, max_aux=2, max_atoms=4)
    print("  basis lt, <=2 aux, <=4 atoms: le=%s ne=%s" % (r["le"], r["ne"]))

    table("8. Polymorphisms")
    print("  all binary relations d=2:", polymorphism_census(
        2, ("majority", "minority", "cyclic", "wnu")))
    print("  all binary relations d=3:", polymorphism_census(3))
    for d in (2, 3):
        named = named_relation_polymorphisms(d)
        print("  named relations on %d-element sample:" % d)
        for name, kinds in named.items():
            print("    %-4s %s" % (name, {k: int(v) for k, v in kinds.items()}))

    table("9. Arc vs path consistency vs oracle")
    c = consistency_census(3, list(REL.values()))
    print("  n=3 all 8 relations: total=%d sat=%d arc-false-sat=%d "
          "path-false-sat=%d path-false-unsat=%d"
          % (c["total"], c["sat"], c["arc_false_sat"],
             c["path_false_sat"], c["path_false_unsat"]))
    c = consistency_census(4, [REL[k] for k in ("lt", "le", "eq", "ne")])
    print("  n=4 {lt,le,eq,ne}: total=%d sat=%d arc-says-sat=%d "
          "path-says-sat=%d" % (c["total"], c["sat"], c["arc_says_sat"],
                                c["path_says_sat"]))

    table("10. Level-n gadget bookkeeping")
    for n in range(2, 9):
        g = gadget_size(n)
        print("  n=%d sample=%d ordered-pairs=%d chain-atoms adjacent=%d "
              "pairwise=%d sign-patterns=%s"
              % (n, g["sample_points"], g["ordered_pairs"],
                 g["chain_atoms_adjacent"], g["chain_atoms_pairwise"],
                 g["sign_patterns"]))

    print("\ntotal %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()
