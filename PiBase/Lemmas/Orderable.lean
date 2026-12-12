module

public import Mathlib
public import PiBase.Properties.OrderableSpace

/-!
# Orderability is invariant under homeomorphisms
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Orderability is transported along homeomorphisms. -/
lemma orderableSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [OrderableSpace X] (e : X ≃ₜ Y) : OrderableSpace Y := by
  obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := X)
  let : LinearOrder Y := LinearOrder.lift' e.symm e.symm.injective
  refine ⟨⟨inferInstance, ⟨?_⟩⟩⟩
  have h1 : (‹TopologicalSpace Y›) = induced e.symm ‹TopologicalSpace X› :=
    e.symm.isInducing.eq_induced
  have h0 : (‹TopologicalSpace X›) = Preorder.topology X :=
    OrderTopology.topology_eq_generate_intervals
  refine (h1.trans ((congrArg (induced e.symm) h0).trans ?_))
  unfold Preorder.topology
  rw [induced_generateFrom_eq]
  congr 1
  have hlt : ∀ x y : Y, x < y ↔ e.symm x < e.symm y := fun _ _ => Iff.rfl
  ext s
  constructor
  · rintro ⟨_, ⟨a, rfl | rfl⟩, rfl⟩
    · refine ⟨e a, Or.inl ?_⟩
      ext y
      simp only [mem_Ioi, mem_preimage, hlt, Homeomorph.symm_apply_apply]
    · refine ⟨e a, Or.inr ?_⟩
      ext y
      simp only [mem_Iio, mem_preimage, hlt, Homeomorph.symm_apply_apply]
  · rintro ⟨a, rfl | rfl⟩
    · refine ⟨_, ⟨e.symm a, Or.inl rfl⟩, ?_⟩
      ext y
      simp only [mem_Ioi, mem_preimage, hlt]
    · refine ⟨_, ⟨e.symm a, Or.inr rfl⟩, ?_⟩
      ext y
      simp only [mem_Iio, mem_preimage, hlt]

end PiBase
