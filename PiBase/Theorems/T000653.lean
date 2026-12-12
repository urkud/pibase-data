module

public import Mathlib
public import PiBase.Properties.ParaLindelofSpace

/-!
# T000653: Paracompact ⇒ Para-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Paracompact ⇒ Para-Lindelöf -/
@[pibase topology T000653]
theorem paraLindelofSpace_of_paracompactSpace (X : Type*) [TopologicalSpace X]
    [ParacompactSpace X] :
    ParaLindelofSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  obtain ⟨β, t, ht, htU, hlf, href⟩ := ParacompactSpace.locallyFinite_refinement (X := X) 𝒰
    (fun U ↦ (U : Set X)) (fun U ↦ h𝒰.1 U U.2) (by simpa [sUnion_eq_iUnion] using h𝒰.2)
  refine ⟨range t, ⟨?_, ?_⟩, ?_, fun x ↦ ?_⟩
  · rintro _ ⟨b, rfl⟩; exact ht b
  · simpa [sUnion_range] using htU
  · rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha⟩ := href b
    exact ⟨a, a.2, ha⟩
  · obtain ⟨U, hU, hfin⟩ := hlf x
    refine ⟨U, hU, (hfin.image t).countable.mono ?_⟩
    rintro V ⟨⟨b, rfl⟩, hV⟩
    exact ⟨b, hV, rfl⟩

end PiBase
