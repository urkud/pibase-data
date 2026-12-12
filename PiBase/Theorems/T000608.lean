module

public import Mathlib
public import PiBase.Properties.SoberSpace

/-!
# T000608: Totally disconnected ⇒ Sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Totally disconnected ⇒ Sober -/
@[pibase topology T000608]
theorem soberSpace_of_totallyDisconnectedSpace (X : Type*) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] :
    SoberSpace X := by
  refine { sober := fun {S} hS hC => ?_ }
  obtain ⟨x, hx⟩ := hS.nonempty
  have hsub : S.Subsingleton := hS.2.isPreconnected.subsingleton
  refine ⟨x, ?_⟩
  have : S = {x} := hsub.eq_singleton_of_mem hx
  show closure {x} = S
  rw [this]; exact isClosed_singleton.closure_eq

end PiBase
