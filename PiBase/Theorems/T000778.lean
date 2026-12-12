module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Lemmas.ParacompactIsolated

/-!
# T000778: Almost discrete ⇒ Hereditarily paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Hereditarily paracompact -/
@[pibase topology T000778]
theorem hereditarilyParacompactSpace_of_almostDiscreteSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] :
    HereditarilyParacompactSpace X := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun S => ?_⟩
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s0, hs0⟩⟩
  · infer_instance
  by_cases hpS : p ∈ S
  · refine paracompactSpace_of_isOpen_singleton ⟨p, hpS⟩ fun x hx => ?_
    have hx' : (x : X) ≠ p := fun e => hx (Subtype.ext e)
    have e : ({x} : Set S) = Subtype.val ⁻¹' {(x : X)} := by ext; simp [Subtype.ext_iff]
    rw [e]
    exact (hp _ hx').preimage continuous_subtypeVal
  · refine paracompactSpace_of_isOpen_singleton ⟨s0, hs0⟩ fun x hx => ?_
    have hx' : (x : X) ≠ p := fun e => hpS (e ▸ x.2)
    have e : ({x} : Set S) = Subtype.val ⁻¹' {(x : X)} := by ext; simp [Subtype.ext_iff]
    rw [e]
    exact (hp _ hx').preimage continuous_subtypeVal

end PiBase
