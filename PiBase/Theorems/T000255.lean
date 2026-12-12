module

public import Mathlib
public import PiBase.Properties.GDeltaSpace

/-!
# T000255: Lindelöf ∧ $G_\delta$ space ⇒ Hereditarily Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ∧ $G_\delta$ space ⇒ Hereditarily Lindelöf -/
@[pibase topology T000255]
theorem hereditarilyLindelofSpace_of_lindelofSpace_of_gDeltaSpace (X : Type*) [TopologicalSpace X]
    [LindelofSpace X] [GDeltaSpace X] :
    HereditarilyLindelofSpace X := by
  refine .of_forall_isOpen fun U hU => ?_
  obtain ⟨T, hTo, hTc, hT⟩ := GDeltaSpace.isGδ _ hU.isClosed_compl
  have : U = (⋂₀ T)ᶜ := by rw [← hT, compl_compl]
  rw [this, compl_sInter]
  refine (hTc.image _).isLindelof_sUnion ?_
  rintro _ ⟨V, hV, rfl⟩
  exact (hTo V hV).isClosed_compl.isLindelof

end PiBase
