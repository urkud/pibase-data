module

public import Mathlib
public import PiBase.Lemmas.Transfinite
public import PiBase.Properties.CountablyTightSpace
public import PiBase.Properties.RadialSpace

/-!
# T000211: Countably tight ∧ Radial ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably tight ∧ Radial ⇒ Fréchet Urysohn -/
@[pibase topology T000211]
theorem frechetUrysohnSpace_of_countablyTightSpace_of_radialSpace (X : Type*) [TopologicalSpace X]
    [CountablyTightSpace X] [RadialSpace X] :
    FrechetUrysohnSpace X := by
  refine ⟨fun A p hp ↦ ?_⟩
  obtain ⟨D, hDA, hDc, hpD⟩ := CountablyTightSpace.exists_countable A p hp
  obtain ⟨ι, _, _, _, _, s, hsD, hlim⟩ := RadialSpace.exists_seq D p hpD
  obtain ⟨u, hu, hulim⟩ := exists_seq_of_transfinite_of_countable hDc
    (Eventually.of_forall hsD) hlim
  exact ⟨u, fun n ↦ hDA (hu n).1, hulim⟩


end PiBase
