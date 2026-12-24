import unittest
from fractions import Fraction
from itertools import product

from ppsamplinglab.core import (
    REL, REL_NAME, arc_consistent, census, chain_instance, compose,
    consistency_census, converse, gadget_size, has_polymorphism,
    longest_strict_chain, min_sample_size, named_relation_polymorphisms,
    path_consistent, polymorphism_census, prob_random_map_ok, sat_on_domain,
    sat_over_q, sign_of, sign_relations_definable,
)


class TestSignAlgebra(unittest.TestCase):
    def test_eight_relations(self):
        self.assertEqual(len(REL), 8)
        self.assertEqual(len(set(REL.values())), 8)

    def test_compose_table_spots(self):
        self.assertEqual(compose(REL["lt"], REL["lt"]), REL["lt"])
        self.assertEqual(compose(REL["lt"], REL["le"]), REL["lt"])
        self.assertEqual(compose(REL["le"], REL["le"]), REL["le"])
        self.assertEqual(compose(REL["lt"], REL["gt"]), REL["any"])
        self.assertEqual(compose(REL["ne"], REL["ne"]), REL["any"])
        self.assertEqual(compose(REL["eq"], REL["ne"]), REL["ne"])

    def test_converse_involution(self):
        for rel in REL.values():
            self.assertEqual(converse(converse(rel)), rel)
        self.assertEqual(converse(REL["lt"]), REL["gt"])
        self.assertEqual(converse(REL["le"]), REL["ge"])
        self.assertEqual(converse(REL["ne"]), REL["ne"])


class TestSampling(unittest.TestCase):
    def test_strict_chain_needs_full_sample(self):
        for n in range(2, 7):
            self.assertEqual(min_sample_size(n, chain_instance(n, True)), n)

    def test_weak_chain_needs_one_point(self):
        for n in range(2, 7):
            self.assertEqual(min_sample_size(n, chain_instance(n, False)), 1)

    def test_antichain_needs_full_sample(self):
        for n in range(2, 7):
            anti = {(i, j): REL["ne"]
                    for i in range(n) for j in range(i + 1, n)}
            self.assertEqual(min_sample_size(n, anti), n)

    def test_unsat_instance(self):
        cyc = {(0, 1): REL["lt"], (1, 2): REL["lt"], (0, 2): REL["gt"]}
        self.assertFalse(sat_over_q(3, cyc))
        self.assertIsNone(min_sample_size(3, cyc))

    def test_census_n3_exact(self):
        c = census(3, [REL[k] for k in ("lt", "le", "eq", "ne", "ge", "gt")])
        self.assertEqual(c["total"], 216)
        self.assertEqual(c["q_sat"], 175)
        self.assertEqual(c["sample_sat"], {1: 27, 2: 144, 3: 175})
        self.assertEqual(c["min_hist"], {1: 27, 2: 117, 3: 31})

    def test_census_n4_sound_and_complete_at_n(self):
        c = census(4, [REL[k] for k in ("lt", "le", "eq", "ne")])
        self.assertEqual(c["total"], 4096)
        self.assertEqual(c["q_sat"], 2351)
        # soundness: sampling never invents a solution
        self.assertEqual(c["false_positive"], {1: 0, 2: 0, 3: 0, 4: 0})
        # completeness only at m = n
        self.assertEqual(c["sample_sat"][4], c["q_sat"])
        self.assertLess(c["sample_sat"][3], c["q_sat"])
        self.assertEqual(c["min_hist"], {1: 64, 2: 1043, 3: 1140, 4: 104})

    def test_longest_chain_formula(self):
        pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        choices = [REL[k] for k in ("lt", "le", "eq", "ge", "gt")]
        for combo in product(choices, repeat=len(pairs)):
            c = dict(zip(pairs, combo))
            self.assertEqual(longest_strict_chain(4, c),
                             min_sample_size(4, c))


class TestRandomMaps(unittest.TestCase):
    def test_chain_probabilities(self):
        self.assertEqual(prob_random_map_ok("chain", 3, 3), Fraction(1, 27))
        self.assertEqual(prob_random_map_ok("chain", 4, 4), Fraction(1, 256))
        self.assertEqual(prob_random_map_ok("chain", 5, 4), Fraction(0))

    def test_weak_and_antichain(self):
        self.assertEqual(prob_random_map_ok("weak", 3, 3), Fraction(10, 27))
        self.assertEqual(prob_random_map_ok("antichain", 3, 3),
                         Fraction(2, 9))
        self.assertEqual(prob_random_map_ok("antichain", 4, 8),
                         Fraction(105, 256))


class TestPpDefinability(unittest.TestCase):
    def test_le_basis(self):
        r = sign_relations_definable(["le"], 3)
        got = {k for k, v in r.items() if v}
        self.assertEqual(got, {"le", "eq", "ge", "any"})

    def test_lt_basis_misses_le_and_ne(self):
        r = sign_relations_definable(["lt"], 3)
        got = {k for k, v in r.items() if v}
        self.assertEqual(got, {"lt", "eq", "gt", "any", "empty"})

    def test_le_plus_ne_is_complete_basis(self):
        for d in (2, 3, 4):
            r = sign_relations_definable(["le", "ne"], d)
            self.assertTrue(all(r.values()), (d, r))

    def test_ne_basis_is_weak(self):
        r = sign_relations_definable(["ne"], 3)
        got = {k for k, v in r.items() if v}
        self.assertEqual(got, {"eq", "ne", "any", "empty"})

    def test_bounded_growth_does_not_help_lt(self):
        # two auxiliary variables and four atoms still cannot pp-define
        # <= or != from < alone (bounded census)
        r = sign_relations_definable(["lt"], 3, max_aux=2, max_atoms=4)
        self.assertFalse(r["le"])
        self.assertFalse(r["ne"])


class TestPolymorphisms(unittest.TestCase):
    def test_census_d2(self):
        c = polymorphism_census(2, ("majority", "minority", "cyclic", "wnu"))
        self.assertEqual(c, {"majority": 16, "minority": 12, "cyclic": 16,
                             "wnu": 16, "total": 16})

    def test_census_d3_majority_minority(self):
        c = polymorphism_census(3)
        self.assertEqual(c, {"majority": 452, "minority": 116, "total": 512})

    def test_ne_obstruction_at_three(self):
        named2 = named_relation_polymorphisms(2)
        named3 = named_relation_polymorphisms(3)
        self.assertTrue(all(named2["ne"].values()))
        self.assertFalse(any(named3["ne"].values()))

    def test_order_relations_have_majority_not_minority(self):
        named3 = named_relation_polymorphisms(3)
        for name in ("lt", "le", "ge", "gt"):
            self.assertTrue(named3[name]["majority"], name)
            self.assertTrue(named3[name]["cyclic"], name)
            self.assertTrue(named3[name]["wnu"], name)
            self.assertFalse(named3[name]["minority"], name)


class TestConsistency(unittest.TestCase):
    def test_path_consistency_decides_n3_all_relations(self):
        c = consistency_census(3, list(REL.values()))
        self.assertEqual(c["total"], 512)
        self.assertEqual(c["sat"], 302)
        self.assertEqual(c["path_false_sat"], 0)
        self.assertEqual(c["path_false_unsat"], 0)
        self.assertEqual(c["arc_false_sat"], 41)

    def test_path_consistency_decides_n4(self):
        c = consistency_census(4, [REL[k] for k in ("lt", "le", "eq", "ne")])
        self.assertEqual(c["total"], 4096)
        self.assertEqual(c["sat"], 2351)
        self.assertEqual(c["path_says_sat"], 2351)
        self.assertEqual(c["arc_says_sat"], 4096)  # arc consistency: useless

    def test_cycle_detected_by_path_not_arc(self):
        cyc = {(0, 1): REL["lt"], (1, 2): REL["lt"], (0, 2): REL["gt"]}
        self.assertTrue(arc_consistent(3, cyc))
        self.assertFalse(path_consistent(3, cyc))


class TestGadgetGrowth(unittest.TestCase):
    def test_sign_patterns_fubini(self):
        self.assertEqual([gadget_size(n)["sign_patterns"]
                          for n in range(2, 8)],
                         [3, 13, 75, 541, 4683, 47293])

    def test_atom_counts(self):
        g = gadget_size(8)
        self.assertEqual(g["chain_atoms_adjacent"], 7)
        self.assertEqual(g["chain_atoms_pairwise"], 28)
        self.assertEqual(g["ordered_pairs"], 64)


if __name__ == "__main__":
    unittest.main()
