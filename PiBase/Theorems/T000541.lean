module

public import Mathlib
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.SigmaConnectedSpace
public import PiBase.Lemmas.Continuum

/-!
# T000541: Path connected ⇒ $\sigma$-connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Path connected ⇒ $\sigma$-connected -/
@[pibase topology T000541]
theorem sigmaConnectedSpace_of_prepathConnectedSpace (X : Type*) [TopologicalSpace X]
    [PrepathConnectedSpace X] :
    SigmaConnectedSpace X := by
  refine ⟨fun F hF hd hU i hi j hj ↦ ?_⟩
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  obtain ⟨γ⟩ := PrepathConnectedSpace.joined x y
  have := subsingleton_of_compactSpace_of_preconnectedSpace (fun n ↦ γ ⁻¹' F n)
    (fun n ↦ (hF n).preimage γ.continuous) (fun a b hab ↦ (hd hab).preimage γ)
    (by rw [← preimage_iUnion, hU, preimage_univ])
  exact this (show (γ ⁻¹' F i).Nonempty from ⟨0, by simpa using hx⟩)
    (show (γ ⁻¹' F j).Nonempty from ⟨1, by simpa using hy⟩)

end PiBase
