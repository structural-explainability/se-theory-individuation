/-
Copyright (c) 2026 Denise M. Case. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Denise M. Case
-/
module

public import SE.Persistence.Commitment.Status

set_option autoImplicit false

/-!
# Domain Change

SE.Individuation.Structural.DomainChange

Bonds `P` and boundaries `D` are fixed relations on a common carrier of atoms.
An eligible domain `S` sees only the bonds and boundaries among its own atoms
(`Within S`). This module states which commitment statuses carry when the domain
grows from `S` to a larger `T`, and which carry when it shrinks:

| Status       | Domain grows                          | Domain shrinks                          |
| ------------ | ------------------------------------- | --------------------------------------- |
| Required     | carries (`required_within_mono`)      | fails                                   |
| Forbidden    | carries (`forbidden_within_mono`)     | fails                                   |
| Undetermined | fails                                 | carries (`undetermined_within_anti`)    |
| Consistent   | fails                                 | carries (`consistent_within_anti`)      |

This refines the BoundaryCompatibility remark that inclusion of atoms alone does
not establish preservation or reflection of connectivity: inclusion preserves
connectivity and boundaries, and reflects neither.
`SETest.Individuation.DomainChange` gives a three-atom example of both failures;
the Alloy model `domain_change.als` finds no smaller one.
-/

namespace SE.Individuation.Structural

@[expose] public section

open SE.Persistence

variable {C : Type}

-- RR.DEFINES: IND.DEF.WITHIN
/-- The pairs of `r` whose atoms both lie in the domain `S`. -/
def Within (S : C → Prop) (r : C → C → Prop) : C → C → Prop :=
  fun x y => S x ∧ S y ∧ r x y

/-- Restricting to a larger domain keeps every pair restricted to a smaller one. -/
theorem within_mono {S T : C → Prop} (hST : ∀ a, S a → T a) {r : C → C → Prop} :
    ∀ x y, Within S r x y → Within T r x y :=
  fun _ _ ⟨hx, hy, h⟩ => ⟨hST _ hx, hST _ hy, h⟩

-- RR.DEFINES: IND.THM.REQUIRED_WITHIN_MONO
/-- A pair required in a domain is required in every larger domain. -/
theorem required_within_mono {S T : C → Prop} (hST : ∀ a, S a → T a)
    {P : C → C → Prop} {x y : C} (h : Required (Within S P) x y) :
    Required (Within T P) x y :=
  Generated.mono (within_mono hST) h

-- RR.DEFINES: IND.THM.FORBIDDEN_WITHIN_MONO
/-- A pair forbidden in a domain is forbidden in every larger domain. -/
theorem forbidden_within_mono {S T : C → Prop} (hST : ∀ a, S a → T a)
    {P D : C → C → Prop} {x y : C} (h : Forbidden (Within S P) (Within S D) x y) :
    Forbidden (Within T P) (Within T D) x y := by
  obtain ⟨u, v, hD, hg⟩ := h
  refine ⟨u, v, within_mono hST u v hD, Generated.mono ?_ hg⟩
  rintro a b (hp | hab)
  · exact Or.inl (within_mono hST a b hp)
  · exact Or.inr hab

-- RR.DEFINES: IND.THM.CONSISTENT_WITHIN_ANTI
/-- Commitments consistent in a domain are consistent in every smaller domain. -/
theorem consistent_within_anti {S T : C → Prop} (hST : ∀ a, S a → T a)
    {P D : C → C → Prop} (h : Consistent (Within T P) (Within T D)) :
    Consistent (Within S P) (Within S D) :=
  Consistent.mono h (within_mono hST) (within_mono hST)

-- RR.DEFINES: IND.THM.UNDETERMINED_WITHIN_ANTI
/-- A pair undetermined in a domain is undetermined in every smaller domain containing it. -/
theorem undetermined_within_anti {S T : C → Prop} (hST : ∀ a, S a → T a)
    {P D : C → C → Prop} {x y : C} (h : Undetermined (Within T P) (Within T D) x y) :
    Undetermined (Within S P) (Within S D) x y :=
  ⟨fun hr => h.1 (required_within_mono hST hr),
    fun hf => h.2 (forbidden_within_mono hST hf)⟩

end

end SE.Individuation.Structural
