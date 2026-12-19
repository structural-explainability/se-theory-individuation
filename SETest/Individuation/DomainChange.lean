/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module -- shake: keep-all

import SE.Individuation.Structural.DomainChange

/-!
# Domain Change Tests

Three atoms. Bonds join `0` with `1` and `1` with `2`; a boundary separates `0`
and `2`. The smaller domain is `{0, 2}`; the larger is all three atoms.

In the smaller domain the commitments are consistent and `0 ~ 2` is not
required. In the larger domain `0 ~ 2` is required through atom `1`, and the
boundary between `0` and `2` is crossed. Neither connectivity nor consistency is
reflected from the larger domain to the smaller, and consistency does not carry
from the smaller to the larger.
-/

namespace SETest.Individuation.DomainChange

open SE.Persistence SE.Individuation.Structural

def bond (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

def boundary (a b : Fin 3) : Prop := a = 0 ∧ b = 2

def small (a : Fin 3) : Prop := a ≠ 1

def large (_ : Fin 3) : Prop := True

/-- No bond lies inside the smaller domain. -/
theorem no_bond_within_small (a b : Fin 3) : ¬ Within small bond a b := by
  rintro ⟨ha, hb, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · exact hb rfl
  · exact ha rfl

theorem not_required_small : ¬ Required (Within small bond) 0 2 := by
  intro hg
  have hEq : Equivalence (fun a b : Fin 3 => a = b) :=
    ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
  have := Generated.le_of_equivalence hEq
    (fun a b h => absurd h (no_bond_within_small a b)) hg
  exact absurd this (by decide)

theorem required_large : Required (Within large bond) 0 2 :=
  Generated.trans (Generated.rel ⟨trivial, trivial, Or.inl ⟨rfl, rfl⟩⟩)
    (Generated.rel ⟨trivial, trivial, Or.inr ⟨rfl, rfl⟩⟩)

theorem consistent_small : Consistent (Within small bond) (Within small boundary) := by
  rintro x y ⟨_, _, rfl, rfl⟩ hg
  exact not_required_small hg

theorem not_consistent_large : ¬ Consistent (Within large bond) (Within large boundary) :=
  fun h => h 0 2 ⟨trivial, trivial, rfl, rfl⟩ required_large

end SETest.Individuation.DomainChange
