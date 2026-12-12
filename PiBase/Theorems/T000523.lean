module

public import Mathlib
public import PiBase.Properties.OrderableSpace
public import PiBase.Properties.PrepathConnectedSpace

/-!
# T000523: LOTS ∧ Path connected ⇒ Locally path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- LOTS ∧ Path connected ⇒ Locally path connected -/
@[pibase topology T000523]
theorem locallyPathConnectedSpace_of_orderableSpace_of_prepathConnectedSpace (X : Type*)
    [TopologicalSpace X] [OrderableSpace X] [PrepathConnectedSpace X] :
    LocallyPathConnectedSpace X := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  have hjoin : ∀ s : Set X, s.OrdConnected → ∀ y ∈ s, ∀ z ∈ s, JoinedIn s y z := by
    intro s hs y hy z hz
    set a := min y z
    set b := max y z
    have hr : Continuous fun x : X ↦ max a (min x b) :=
      continuous_const.max (continuous_id.min continuous_const)
    have hfix : ∀ w ∈ Icc a b, max a (min w b) = w := fun w hw ↦ by
      rw [min_eq_left hw.2, max_eq_right hw.1]
    obtain ⟨γ⟩ := PrepathConnectedSpace.joined y z
    refine ⟨((γ.map hr).cast (hfix y left_mem_uIcc).symm (hfix z right_mem_uIcc).symm),
      fun t ↦ hs.uIcc_subset hy hz ?_⟩
    exact ⟨le_max_left _ _, max_le inf_le_sup (min_le_right _ _)⟩
  have hbasis : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id := fun x ↦
    ⟨fun t ↦ ⟨fun h ↦ ⟨_, ⟨ordConnectedComponent_mem_nhds.2 h, inferInstance⟩,
      ordConnectedComponent_subset⟩, fun ⟨_, ⟨hs, _⟩, hst⟩ ↦ mem_of_superset hs hst⟩⟩
  refine LocallyPathConnectedSpace.of_bases hbasis fun x s hs ↦ ?_
  exact isPathConnected_iff.2 ⟨⟨x, mem_of_mem_nhds hs.1⟩, hjoin s hs.2⟩

end PiBase
