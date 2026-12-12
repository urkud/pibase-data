module

public import Mathlib
public import PiBase.Properties.USSpace

/-!
# T000230: First countable ∧ US ⇒ $T_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ∧ US ⇒ $T_2$ -/
@[pibase topology T000230]
theorem t2Space_of_firstCountableTopology_of_usSpace (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] [USSpace X] :
    T2Space X := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
  by_contra h
  have : (𝓝 x ⊓ 𝓝 y).NeBot := ⟨fun h' ↦ h (disjoint_iff.2 h')⟩
  obtain ⟨u, hu⟩ := (𝓝 x ⊓ 𝓝 y).exists_seq_tendsto
  exact hxy (USSpace.eq_of_tendsto u x y (hu.mono_right inf_le_left)
    (hu.mono_right inf_le_right))

end PiBase
