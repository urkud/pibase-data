module

public import Mathlib
public import PiBase.Constructors
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.FixedPointProperty

/-!
# Lemmas about the excluded point topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ExcludedPoint

variable {X : Type*} {p : X}

/-- Open sets of `WithTopology X (excludedPointTopology p)`: the whole space and the sets
omitting `p`. -/
theorem isOpen_iff {s : Set (WithTopology X (excludedPointTopology p))} :
    IsOpen s ↔ s = univ ∨ WithTopology.toTopology _ p ∉ s := by
  rw [WithTopology.isOpen_iff]
  change _ = univ ∨ p ∉ _ ↔ _
  rw [← preimage_univ, (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

/-- In the excluded point topology, every singleton other than the excluded point is open. -/
theorem isOpen_singleton {x : WithTopology X (excludedPointTopology p)}
    (hx : x ≠ WithTopology.toTopology _ p) : IsOpen {x} :=
  isOpen_iff.2 (.inr fun h ↦ hx h.symm)

/-- The excluded point topology is Alexandrov discrete. -/
theorem alexandrovDiscrete : AlexandrovDiscrete (WithTopology X (excludedPointTopology p)) where
  isOpen_sInter S hS := by
    by_cases h : ∃ s ∈ S, WithTopology.toTopology _ p ∉ s
    · obtain ⟨s, hs, hps⟩ := h
      exact isOpen_iff.2 (.inr fun h ↦ hps (h s hs))
    · push Not at h
      refine isOpen_iff.2 (.inl (sInter_eq_univ.2 fun s hs ↦ ?_))
      exact (isOpen_iff.1 (hS s hs)).resolve_right (not_not.2 (h s hs))

/-- The excluded point topology has the fixed point property. -/
theorem fixedPointProperty : FixedPointProperty (WithTopology X (excludedPointTopology p)) where
  exists_fixed f := by
    by_cases h : f (WithTopology.toTopology _ p) = WithTopology.toTopology _ p
    · exact ⟨_, h⟩
    refine ⟨f (WithTopology.toTopology _ p), ?_⟩
    have hU := (isOpen_singleton h).preimage f.continuous
    have : f ⁻¹' {f (WithTopology.toTopology _ p)} = univ :=
      (isOpen_iff.1 hU).resolve_right (not_not.2 rfl)
    exact eq_univ_iff_forall.1 this _

/-- The excluded point topology on a nontrivial type is almost discrete. -/
theorem almostDiscreteSpace [Nontrivial X] :
    AlmostDiscreteSpace (WithTopology X (excludedPointTopology p)) := by
  refine ⟨WithTopology.toTopology _ p, ?_, fun x hx ↦ isOpen_singleton hx⟩
  rw [isOpen_iff, not_or, not_not]
  refine ⟨fun h ↦ ?_, rfl⟩
  obtain ⟨y, hy⟩ := exists_ne p
  have : WithTopology.toTopology _ y ∈ ({WithTopology.toTopology _ p} :
      Set (WithTopology X (excludedPointTopology p))) := h ▸ mem_univ _
  exact hy (WithTopology.toTopology_injective _ this)

end PiBase.ExcludedPoint
