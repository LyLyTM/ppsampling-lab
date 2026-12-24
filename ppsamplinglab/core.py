"""pp-sampling / temporal CSP laboratory (self-defined model).

Inspired by the abstract of arXiv:2612.39370, "Sampling as a Reduction
between Constraint Satisfaction Problems" (Rydval & Spiess, submitted
23 Dec 2026).  Only the abstract was read; this module does NOT reproduce
the authors' gadgets, proofs, or the structure Z_2 <- 2.  It defines its
own explicit toy model and measures it exactly:

* A temporal (point-algebra) constraint between two variables is a set of
  allowed signs of x - y, a subset of {<, =, >}.  There are 8 such
  relations.  Satisfiability over the rationals Q depends only on signs.
* "Sampling" at level m means restricting every variable to a sample of
  m distinct rationals {0, ..., m-1} (order-isomorphic to any m sample
  points).  Sampling is always sound (a sample solution is a Q solution);
  completeness is the question: how large must m be, as a function of the
  instance size n, before every Q-satisfiable instance stays satisfiable?
* Bounded primitive-positive (pp) definability of sign relations from a
  basis, on finite domains of size 2, 3, 4 (formulas with at most one
  auxiliary variable and at most three atoms).
* Polymorphisms (majority / minority / cyclic / weak near-unanimity) of
  binary relations on 2- and 3-element domains.
* Arc consistency vs path consistency vs the brute-force oracle.

All counts are exact integers; probabilities are fractions.Fraction.
Standard library only.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb

# ---------------------------------------------------------------- signs

LT, EQ, GT = "<", "=", ">"
SIGNS = (LT, EQ, GT)

# Named temporal relations as frozensets of allowed signs of x - y.
REL = {
    "lt": frozenset({LT}),
    "le": frozenset({LT, EQ}),
    "eq": frozenset({EQ}),
    "ne": frozenset({LT, GT}),
    "ge": frozenset({EQ, GT}),
    "gt": frozenset({GT}),
    "any": frozenset({LT, EQ, GT}),
    "empty": frozenset(),
}
REL_NAME = {v: k for k, v in REL.items()}


def sign_of(x, y):
    if x < y:
        return LT
    if x > y:
        return GT
    return EQ


def converse(rel):
    swap = {LT: GT, EQ: EQ, GT: LT}
    return frozenset(swap[s] for s in rel)


def compose(r, s):
    """Signs of x - z possible when sign(x-y) in r and sign(y-z) in s."""
    out = set()
    # witnesses on a small grid are enough: signs only depend on order
    for x in range(5):
        for y in range(5):
            if sign_of(x, y) not in r:
                continue
            for z in range(5):
                if sign_of(y, z) in s:
                    out.add(sign_of(x, z))
    return frozenset(out)


def holds(rel, x, y):
    return sign_of(x, y) in rel


# ------------------------------------------------------------- instances
# An instance is (n, constraints) where constraints maps (i, j), i < j,
# to a frozenset of allowed signs of x_i - x_j.  Missing pair = "any".

def assignment_ok(constraints, values):
    for (i, j), rel in constraints.items():
        if sign_of(values[i], values[j]) not in rel:
            return False
    return True


def sat_on_domain(n, constraints, m):
    """Satisfiable with every value in {0, ..., m-1}?"""
    for values in product(range(m), repeat=n):
        if assignment_ok(constraints, values):
            return True
    return False


def sat_over_q(n, constraints):
    """Satisfiable over Q.  Sign constraints compress to ranks 0..n-1."""
    return sat_on_domain(n, constraints, n)


def min_sample_size(n, constraints):
    """Smallest sample size m that keeps the instance satisfiable.

    None if the instance is unsatisfiable over Q.
    """
    for m in range(1, n + 1):
        if sat_on_domain(n, constraints, m):
            return m
    return None


def census(n, choices):
    """All instances whose every pair constraint comes from `choices`.

    Returns dict with counts: total, q_sat, sample_sat[m] for m=1..n,
    false_positive[m] (sample sat but Q unsat -- soundness violations),
    and min_sample histogram over Q-satisfiable instances.
    """
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    total = 0
    q_sat = 0
    sample_sat = {m: 0 for m in range(1, n + 1)}
    false_positive = {m: 0 for m in range(1, n + 1)}
    min_hist = {}
    for combo in product(choices, repeat=len(pairs)):
        constraints = dict(zip(pairs, combo))
        total += 1
        q = sat_over_q(n, constraints)
        if q:
            q_sat += 1
            ms = min_sample_size(n, constraints)
            min_hist[ms] = min_hist.get(ms, 0) + 1
        for m in range(1, n + 1):
            s = sat_on_domain(n, constraints, m)
            if s:
                sample_sat[m] += 1
                if not q:
                    false_positive[m] += 1
    return {
        "total": total,
        "q_sat": q_sat,
        "sample_sat": sample_sat,
        "false_positive": false_positive,
        "min_hist": min_hist,
    }


def chain_instance(n, strict=True):
    """x_0 < x_1 < ... (strict) or x_0 <= x_1 <= ... (weak), adjacent only."""
    rel = REL["gt"] if strict else REL["ge"]  # sign of x_i - x_{i+1}
    return {(i, i + 1): rel for i in range(n - 1)}


def longest_strict_chain(n, constraints):
    """For constraints over {lt, le, eq} (directed reading), the size of
    the longest chain of strict steps after contracting equalities.

    constraints use sign of x_i - x_j for i < j.  Returns None if the
    instance is unsatisfiable, else the predicted minimum sample size:
    (max number of strict edges on a directed path) + 1.
    """
    # union-find for equalities
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    edges = []  # (u, v, w): x_v >= x_u + w, w in {0, 1}
    for (i, j), rel in constraints.items():
        if rel == REL["eq"]:
            parent[find(i)] = find(j)
        elif rel == REL["lt"]:      # x_i < x_j
            edges.append((i, j, 1))
        elif rel == REL["gt"]:      # x_i > x_j
            edges.append((j, i, 1))
        elif rel == REL["le"]:      # x_i <= x_j
            edges.append((i, j, 0))
        elif rel == REL["ge"]:      # x_i >= x_j
            edges.append((j, i, 0))
        else:
            raise ValueError("relation outside {lt, le, eq} family: %r" % (rel,))
    # Bellman-Ford longest paths on contracted graph; positive cycle = unsat
    nodes = sorted({find(i) for i in range(n)})
    dist = {v: 0 for v in nodes}
    cedges = [(find(u), find(v), w) for (u, v, w) in edges]
    for _ in range(len(nodes)):
        changed = False
        for u, v, w in cedges:
            if dist[v] < dist[u] + w:
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            break
    else:
        return None
    for u, v, w in cedges:
        if dist[v] < dist[u] + w:
            return None
    return max(dist.values()) + 1


# ------------------------------------------------- random sampling maps

def prob_random_map_ok(kind, n, m):
    """Exact probability that a uniform random map of n variables into an
    m-element sample already satisfies the canonical instance:

    kind='chain'     x_0 < x_1 < ... < x_{n-1}   (strict)
    kind='weak'      x_0 <= x_1 <= ... <= x_{n-1}
    kind='antichain' all values pairwise distinct (!= everywhere)
    """
    total = m ** n
    if kind == "chain":
        good = comb(m, n) if m >= n else 0
    elif kind == "weak":
        good = comb(m + n - 1, n)
    elif kind == "antichain":
        good = 1
        for k in range(n):
            good *= (m - k)
        if m < n:
            good = 0
    else:
        raise ValueError(kind)
    return Fraction(good, total)


# ------------------------------------------- bounded pp-definability

def _relation_on_domain(rel, d):
    return frozenset((x, y) for x in range(d) for y in range(d)
                     if sign_of(x, y) in rel)


def pp_definable_bounded(basis_names, d, max_aux=1, max_atoms=3):
    """Binary relations on {0..d-1} pp-definable from the named basis
    relations by a formula with at most `max_aux` auxiliary variables
    and at most `max_atoms` atoms (conjunction + existential aux vars;
    free variables are 0 and 1, aux variables are 2..).

    Returns the set of definable relations (frozensets of pairs).
    This is a bounded census, not full pp-definability.
    """
    nvars = 2 + max_aux
    atoms = []
    for name in basis_names:
        rel = _relation_on_domain(REL[name], d)
        for a in range(nvars):
            for b in range(nvars):
                atoms.append((rel, a, b))
    # equality atoms x = y are always available in pp formulas
    eq_rel = _relation_on_domain(REL["eq"], d)
    for a in range(nvars):
        for b in range(nvars):
            atoms.append((eq_rel, a, b))
    definable = set()
    # the trivially true relation (empty conjunction)
    definable.add(frozenset((x, y) for x in range(d) for y in range(d)))
    for k in range(1, max_atoms + 1):
        for combo in combinations(range(len(atoms)), k):
            chosen = [atoms[i] for i in combo]
            proj = set()
            for values in product(range(d), repeat=nvars):
                if all((values[a], values[b]) in rel for rel, a, b in chosen):
                    proj.add((values[0], values[1]))
            definable.add(frozenset(proj))
    return definable


def sign_relations_definable(basis_names, d, max_aux=1, max_atoms=3):
    """Which of the 8 sign relations (restricted to the d-element sample)
    are bounded-pp-definable from the basis?  Returns dict name -> bool.
    Note: on a small sample distinct sign relations can coincide
    (e.g. on d=1, lt = empty); callers should use d >= 2.
    """
    definable = pp_definable_bounded(basis_names, d, max_aux, max_atoms)
    return {name: _relation_on_domain(REL[name], d) in definable
            for name in REL}


# ------------------------------------------------------- polymorphisms
# Ternary operations.  Types:
#   majority: f(x,x,y)=f(x,y,x)=f(y,x,x)=x
#   minority: f(x,x,y)=f(x,y,x)=f(y,x,x)=y
#   cyclic:   f(x,y,z)=f(y,z,x)
#   wnu:      f(y,x,x)=f(x,y,x)=f(x,x,y)   (weak near-unanimity, arity 3)

def _type_orbits(d, kind):
    """Partition of D^3 into orbits forced equal by the type, plus the
    value forced on an orbit (or None if free)."""
    forced = {}
    parent = {}

    def find(t):
        parent.setdefault(t, t)
        while parent[t] != t:
            parent[t] = parent[parent[t]]
            t = parent[t]
        return t

    def union(a, b):
        parent[find(a)] = find(b)

    for x in range(d):
        for y in range(d):
            if kind == "majority":
                for t in ((x, x, y), (x, y, x), (y, x, x)):
                    forced[t] = x
            elif kind == "minority":
                for t in ((x, x, y), (x, y, x), (y, x, x)):
                    forced[t] = y
            elif kind == "wnu":
                union((y, x, x), (x, y, x))
                union((x, y, x), (x, x, y))
    if kind == "cyclic":
        for t in product(range(d), repeat=3):
            union(t, (t[1], t[2], t[0]))
    orbits = {}
    for t in product(range(d), repeat=3):
        orbits.setdefault(find(t), []).append(t)
    result = []
    for members in orbits.values():
        vals = {forced[t] for t in members if t in forced}
        assert len(vals) <= 1, (kind, members, vals)
        result.append((members, vals.pop() if vals else None))
    return result


def has_polymorphism(relations, d, kind):
    """Does some ternary operation of the given type preserve every
    binary relation in `relations` (sets of pairs on {0..d-1})?
    Backtracking over type-orbits with preservation pruning."""
    orbits = _type_orbits(d, kind)
    free = [(members) for members, val in orbits if val is None]
    fixed = {}
    for members, val in orbits:
        if val is not None:
            for t in members:
                fixed[t] = val
    # preservation constraints: for each relation R and triples of pairs
    # (a1,b1),(a2,b2),(a3,b3) in R: (f(a), f(b)) must be in R.
    constraints = []
    for rel in relations:
        pairs = sorted(rel)
        for p1 in pairs:
            for p2 in pairs:
                for p3 in pairs:
                    constraints.append(
                        (rel, (p1[0], p2[0], p3[0]), (p1[1], p2[1], p3[1])))

    assign = dict(fixed)

    def consistent():
        for rel, ta, tb in constraints:
            if ta in assign and tb in assign:
                if (assign[ta], assign[tb]) not in rel:
                    return False
        return True

    if not consistent():
        return False
    # order free orbits by how many constraints mention them
    def mentions(members):
        s = set(members)
        return sum(1 for _, ta, tb in constraints if ta in s or tb in s)

    free.sort(key=mentions, reverse=True)

    def search(idx):
        if idx == len(free):
            return True
        members = free[idx]
        for v in range(d):
            for t in members:
                assign[t] = v
            if consistent() and search(idx + 1):
                return True
            for t in members:
                del assign[t]
        return False

    return search(0)


def polymorphism_census(d, kinds=("majority", "minority")):
    """Over all 2^(d*d) binary relations on d elements, how many admit a
    polymorphism of each type?  Feasible for d=2 (16 relations, all
    kinds) and d=3 majority/minority (512 relations)."""
    cells = [(x, y) for x in range(d) for y in range(d)]
    counts = {k: 0 for k in kinds}
    total = 0
    for mask in range(1 << len(cells)):
        rel = frozenset(cells[i] for i in range(len(cells)) if mask >> i & 1)
        total += 1
        for kind in kinds:
            if has_polymorphism([rel], d, kind):
                counts[kind] += 1
    counts["total"] = total
    return counts


def named_relation_polymorphisms(d, kinds=("majority", "minority",
                                            "cyclic", "wnu")):
    """For each named sign relation restricted to a d-element sample,
    which polymorphism types preserve it?"""
    out = {}
    for name in ("lt", "le", "eq", "ne", "ge", "gt", "any"):
        rel = _relation_on_domain(REL[name], d)
        out[name] = {kind: has_polymorphism([rel], d, kind) for kind in kinds}
    return out


# ------------------------------------------- arc / path consistency

def _full_sign_matrix(n, constraints):
    """R[i][j] = allowed signs of x_i - x_j for all i, j."""
    R = [[REL["any"]] * n for _ in range(n)]
    for i in range(n):
        R[i][i] = REL["eq"]
    for (i, j), rel in constraints.items():
        R[i][j] = rel
        R[j][i] = converse(rel)
    return R


def arc_consistent(n, constraints):
    """Every allowed sign of every pair has support in the sample of
    values {0..n-1}... here: pairwise support over Q, i.e. no empty
    relation and R[i][j] = converse(R[j][i]) already enforced; the
    nontrivial check is that each sign s in R[i][j] is realisable
    together with R[i][i], R[j][j] -- always true.  So arc consistency
    for point algebra = no empty pair relation.  Kept explicit because
    the census shows how weak that is."""
    R = _full_sign_matrix(n, constraints)
    return all(R[i][j] for i in range(n) for j in range(n))


def path_consistent(n, constraints):
    """Path consistency: R[i][j] &= compose(R[i][k], R[k][j]) to fixpoint.
    Returns True if no relation becomes empty."""
    R = _full_sign_matrix(n, constraints)
    changed = True
    while changed:
        changed = False
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                new = R[i][j]
                for k in range(n):
                    if k in (i, j):
                        continue
                    new = new & compose(R[i][k], R[k][j])
                if not new:
                    return False
                if new != R[i][j]:
                    R[i][j] = new
                    R[j][i] = converse(new)
                    changed = True
    return True


def consistency_census(n, choices):
    """Compare arc consistency, path consistency and the oracle over all
    instances with pair constraints from `choices`."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    out = {"total": 0, "sat": 0, "arc_says_sat": 0, "path_says_sat": 0,
           "arc_false_sat": 0, "path_false_sat": 0,
           "arc_false_unsat": 0, "path_false_unsat": 0}
    for combo in product(choices, repeat=len(pairs)):
        constraints = dict(zip(pairs, combo))
        sat = sat_over_q(n, constraints)
        arc = arc_consistent(n, constraints)
        path = path_consistent(n, constraints)
        out["total"] += 1
        out["sat"] += sat
        out["arc_says_sat"] += arc
        out["path_says_sat"] += path
        out["arc_false_sat"] += arc and not sat
        out["path_false_sat"] += path and not sat
        out["arc_false_unsat"] += sat and not arc
        out["path_false_unsat"] += sat and not path
    return out


# ------------------------------------------------------- gadget growth

def gadget_size(n):
    """Toy level-n sampling gadget bookkeeping: a sample of n points has
    n^2 ordered pairs; enforcing a strict chain needs n-1 adjacent atoms
    (transitivity does the rest) vs n(n-1)/2 pairwise atoms; the number
    of sign patterns of n variables (weak orders / Fubini numbers) is
    computed exactly by enumeration for n <= 7, else None."""
    patterns = None
    if n <= 7:
        seen = set()
        for values in product(range(n), repeat=n):
            seen.add(tuple(sign_of(values[i], values[j])
                           for i in range(n) for j in range(i + 1, n)))
        patterns = len(seen)
    return {
        "sample_points": n,
        "ordered_pairs": n * n,
        "chain_atoms_adjacent": n - 1,
        "chain_atoms_pairwise": n * (n - 1) // 2,
        "sign_patterns": patterns,
    }
