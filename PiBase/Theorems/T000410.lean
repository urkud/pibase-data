module

public import Mathlib
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000410: Has a coarser separable metrizable topology ⇒ Submetrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a coarser separable metrizable topology ⇒ Submetrizable -/
@[pibase topology T000410]
theorem submetrizableSpace_of_hasCoarserSeparableMetrizableTopology (X : Type*)
    [TopologicalSpace X] [HasCoarserSeparableMetrizableTopology X] :
    SubmetrizableSpace X := by
  exact ⟨HasCoarserSeparableMetrizableTopology.exists_coarser (X := X).imp
    fun _ h ↦ ⟨h.1, h.2.2⟩⟩

end PiBase
