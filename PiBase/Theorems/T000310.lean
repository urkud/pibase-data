module

public import Mathlib
public import PiBase.Properties.HasClosedRetracts

/-!
# T000310: $T_2$ ⇒ Has closed retracts
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ Has closed retracts -/
@[pibase topology T000310]
theorem hasClosedRetracts_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    HasClosedRetracts X := by
  constructor
  rintro A ⟨r, hr, hra⟩
  have : A = {x | ((r x : A) : X) = x} := by
    ext x
    exact ⟨fun hx ↦ by simp [show r x = ⟨x, hx⟩ from hra ⟨x, hx⟩], fun hx ↦ hx ▸ (r x).2⟩
  rw [this]
  exact isClosed_eq (continuous_subtypeVal.comp hr) continuous_id


end PiBase
