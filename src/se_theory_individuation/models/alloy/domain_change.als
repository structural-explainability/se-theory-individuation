-- domain_change.als
--
-- Commitment statuses when the eligible domain grows or shrinks.
--
-- Lean definitions and theorems (reference/*.toml):
--   IND.DEF.BOND_GENERATED, IND.THM.CONSISTENT_IFF_NO_SEPARATED_CONNECTED,
--   IND.THM.FORBIDDEN_IFF_EXTEND_CONNECTS
-- Persistence (se-theory-persistence):
--   PS.DEF.CONSISTENT, PS.DEF.REQUIRED, PS.DEF.FORBIDDEN, PS.DEF.UNDETERMINED
--
-- Interpretation:
--   Atom      an atom; the common carrier of both domains.
--   bond      proposed bonds on atoms: same-whole co-membership (P).
--   dist      independently warranted boundaries: different wholes (D).
--   small     the smaller eligible domain.
--   large     the larger eligible domain; small is contained in large.
-- Each domain sees only the bonds and boundaries among its own atoms.
-- Statuses are asked only of pairs of atoms in the smaller domain.
--
-- The Persistence definitions are written directly here; they mirror
-- se-theory-persistence's commitments.als. Lean source is authoritative.

sig Atom {}

one sig W {
  bond: Atom -> Atom,
  dist: Atom -> Atom,
  small: set Atom,
  large: set Atom
} {
  small in large
}

fun within[r: Atom -> Atom, S: set Atom]: Atom -> Atom { r & S -> S }

fun generated[P: Atom -> Atom]: Atom -> Atom { *(P + ~P) & Atom -> Atom }

pred Consistent[P, D: Atom -> Atom] { no D & generated[P] }

pred Required[P: Atom -> Atom, x, y: Atom] { x -> y in generated[P] }

pred Forbidden[P, D: Atom -> Atom, x, y: Atom] { not Consistent[P + x -> y, D] }

pred Undetermined[P, D: Atom -> Atom, x, y: Atom] {
  not Required[P, x, y]
  not Forbidden[P, D, x, y]
}

fun Ps: Atom -> Atom { within[W.bond, W.small] }
fun Ds: Atom -> Atom { within[W.dist, W.small] }
fun Pl: Atom -> Atom { within[W.bond, W.large] }
fun Dl: Atom -> Atom { within[W.dist, W.large] }

-- === Extension ===

assert RequiredExtends {
  all x, y: W.small | Required[Ps, x, y] implies Required[Pl, x, y]
}
RequiredExtends_5: check RequiredExtends for 5 Atom

assert ForbiddenExtends {
  all x, y: W.small | Forbidden[Ps, Ds, x, y] implies Forbidden[Pl, Dl, x, y]
}
ForbiddenExtends_5: check ForbiddenExtends for 5 Atom

assert ConsistentExtends { Consistent[Ps, Ds] implies Consistent[Pl, Dl] }
ConsistentExtends_1: check ConsistentExtends for exactly 1 Atom
ConsistentExtends_2: check ConsistentExtends for exactly 2 Atom

-- Boundaries among the original atoms stay respected after extension.
assert OriginalBoundariesExtend {
  Consistent[Ps, Ds] implies no Ds & generated[Pl]
}
OriginalBoundariesExtend_2: check OriginalBoundariesExtend for exactly 2 Atom
OriginalBoundariesExtend_3: check OriginalBoundariesExtend for exactly 3 Atom

pred UndeterminedExtendsToRequired {
  Consistent[Pl, Dl]
  some x, y: W.small | Undetermined[Ps, Ds, x, y] and Required[Pl, x, y]
}
UndeterminedExtendsToRequired_2: run UndeterminedExtendsToRequired for exactly 2 Atom
UndeterminedExtendsToRequired_3: run UndeterminedExtendsToRequired for exactly 3 Atom

pred UndeterminedExtendsToForbidden {
  Consistent[Pl, Dl]
  some x, y: W.small | Undetermined[Ps, Ds, x, y] and Forbidden[Pl, Dl, x, y]
}
UndeterminedExtendsToForbidden_2: run UndeterminedExtendsToForbidden for exactly 2 Atom
UndeterminedExtendsToForbidden_3: run UndeterminedExtendsToForbidden for exactly 3 Atom

-- === Restriction ===

assert ConsistentRestricts { Consistent[Pl, Dl] implies Consistent[Ps, Ds] }
ConsistentRestricts_5: check ConsistentRestricts for 5 Atom

assert UndeterminedRestricts {
  all x, y: W.small | Undetermined[Pl, Dl, x, y] implies Undetermined[Ps, Ds, x, y]
}
UndeterminedRestricts_5: check UndeterminedRestricts for 5 Atom

assert RequiredRestricts {
  all x, y: W.small | Required[Pl, x, y] implies Required[Ps, x, y]
}
RequiredRestricts_2: check RequiredRestricts for exactly 2 Atom
RequiredRestricts_3: check RequiredRestricts for exactly 3 Atom

-- The larger domain is consistent, so the status is not an artifact of
-- inconsistency.
assert ForbiddenRestricts {
  Consistent[Pl, Dl] implies
    (all x, y: W.small | Forbidden[Pl, Dl, x, y] implies Forbidden[Ps, Ds, x, y])
}
ForbiddenRestricts_2: check ForbiddenRestricts for exactly 2 Atom
ForbiddenRestricts_3: check ForbiddenRestricts for exactly 3 Atom
