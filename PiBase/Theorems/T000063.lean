module

public import Mathlib
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace

/-!
# T000063: Locally injectively path connected ⇒ Locally path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally injectively path connected ⇒ Locally path connected

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T63/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000063]
theorem locallyPathConnectedSpace_of_locallyInjectivelyPathConnectedSpace (X : Type*)
    [TopologicalSpace X] [LocallyInjectivelyPathConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  have hb := LocallyInjectivelyPathConnectedSpace.isTopologicalBasis (X := X)
  refine ⟨fun x ↦ (hb.nhds_hasBasis (a := x)).to_hasBasis (fun t ht ↦ ?_) fun s hs ↦ ?_⟩
  · obtain ⟨⟨hto, hti⟩, hxt⟩ := ht
    refine ⟨t, ⟨hto.mem_nhds hxt, ?_⟩, subset_rfl⟩
    refine ⟨x, hxt, fun y hy ↦ ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ JoinedIn.refl hxt
    · obtain ⟨γ, -⟩ := InjectivelyPathConnectedSpace.exists_path (X := t) ⟨x, hxt⟩ ⟨y, hy⟩
        (fun h ↦ hxy (congrArg Subtype.val h))
      exact ⟨γ.map continuous_subtypeVal, fun i ↦ (γ i).2⟩
  · obtain ⟨t, ht, hxt, hts⟩ := hb.mem_nhds_iff.1 hs.1
    exact ⟨t, ⟨ht, hxt⟩, hts⟩

end PiBase
