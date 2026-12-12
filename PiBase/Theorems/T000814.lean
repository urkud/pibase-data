module

public import Mathlib
public import PiBase.Properties.TorontoSpace

/-!
# T000814: Indiscrete ⇒ Toronto
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Indiscrete ⇒ Toronto -/
@[pibase topology T000814]
theorem torontoSpace_of_indiscreteTopology (X : Type*) [TopologicalSpace X] [IndiscreteTopology X] :
    TorontoSpace X := by
  refine ⟨fun Y hY => ?_⟩
  have : IndiscreteTopology Y := IndiscreteTopology.of_forall_inseparable fun x y =>
    Topology.IsInducing.subtypeVal.inseparable_iff.1 (Inseparable.all x.1 y.1)
  obtain ⟨e⟩ := Cardinal.eq.1 hY
  exact ⟨{ e with
    continuous_toFun := continuous_of_indiscreteTopology
    continuous_invFun := continuous_of_indiscreteTopology }⟩

end PiBase
