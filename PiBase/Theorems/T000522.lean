module

public import Mathlib
public import PiBase.Properties.OrderableSpace

/-!
# T000522: LOTS ∧ Connected ⇒ Locally connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- LOTS ∧ Connected ⇒ Locally connected -/
@[pibase topology T000522]
theorem locallyConnectedSpace_of_orderableSpace_of_preconnectedSpace (X : Type*)
    [TopologicalSpace X] [OrderableSpace X] [PreconnectedSpace X] :
    LocallyConnectedSpace X := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  have hIcc : ∀ a b : X, a ≤ b → IsPreconnected (Icc a b) := fun a b hab ↦ by
    have hr : Continuous fun x : X ↦ max a (min x b) :=
      continuous_const.max (continuous_id.min continuous_const)
    convert isPreconnected_univ.image _ hr.continuousOn
    ext y
    simp only [mem_Icc, image_univ, mem_range]
    refine ⟨fun h ↦ ⟨y, by rw [min_eq_left h.2, max_eq_right h.1]⟩, ?_⟩
    rintro ⟨x, rfl⟩
    exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hbasis : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id := fun x ↦
    ⟨fun t ↦ ⟨fun h ↦ ⟨_, ⟨ordConnectedComponent_mem_nhds.2 h, inferInstance⟩,
      ordConnectedComponent_subset⟩, fun ⟨_, ⟨hs, _⟩, hst⟩ ↦ mem_of_superset hs hst⟩⟩
  refine locallyConnectedSpace_of_connected_bases (fun _ s ↦ s) _ hbasis fun x s hs ↦ ?_
  refine isPreconnected_of_forall_pair fun y hy z hz ↦ ⟨uIcc y z, hs.2.uIcc_subset hy hz,
    left_mem_uIcc, right_mem_uIcc, hIcc _ _ inf_le_sup⟩

end PiBase
