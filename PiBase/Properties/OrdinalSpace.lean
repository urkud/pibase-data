module

public import PiBase.Properties.Common

/-!
# Ordinal space (P000190)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology is the order topology of some well-order. -/
@[pibase topology P000190]
class OrdinalSpace (X : Type*) [TopologicalSpace X] : Prop where
  exists_order : ∃ _ : LinearOrder X, WellFoundedLT X ∧ OrderTopology X

universe u in
/-- A space is an ordinal space iff it is homeomorphic to an ordinal `a`, i.e., to `Set.Iio a`
with the order topology. -/
theorem ordinalSpace_iff_nonempty_homeomorph_Iio (X : Type u) [TopologicalSpace X] :
    OrdinalSpace X ↔ ∃ a : Ordinal.{u}, Nonempty (X ≃ₜ Iio a) := by
  refine ⟨fun ⟨_, _, _⟩ ↦ ?_, fun ⟨a, ⟨e⟩⟩ ↦ ⟨?_⟩⟩
  · let e : Iio (Ordinal.type (α := X) (· < ·)) ≃o X := OrderIso.ofRelIsoLT (Ordinal.enum _)
    exact ⟨_, ⟨e.toHomeomorph.symm⟩⟩
  · let : LinearOrder X := LinearOrder.lift' e e.injective
    have hmono : StrictMono e := fun _ _ h ↦ h
    refine ⟨this, hmono.wellFoundedLT, ⟨?_⟩⟩
    rw [e.isInducing.eq_induced]
    exact hmono.induced_topology_eq_preorder (by rw [e.range_coe]; exact ordConnected_univ)

end PiBase
