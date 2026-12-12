module

public import Mathlib
public import PiBase.Properties.DevelopableSpace

/-!
# Developable spaces from a family of neighborhoods

A convenient criterion for developability: it suffices to have open sets `U n x ∋ x` such that
for every neighborhood `t` of `x` there is `n` with `U n y ⊆ t` whenever `x ∈ U n y`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Criterion for developability using the open covers `{U n y | y : X}`. -/
theorem developableSpace_of_forall_exists {X : Type*} [TopologicalSpace X]
    (U : ℕ → X → Set X) (hU : ∀ n x, IsOpen (U n x)) (hx : ∀ n x, x ∈ U n x)
    (hb : ∀ x, ∀ t ∈ 𝓝 x, ∃ n, ∀ y, x ∈ U n y → U n y ⊆ t) : DevelopableSpace X := by
  refine ⟨fun n ↦ range (U n), fun n ↦ ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hU n y
  · refine eq_univ_of_forall fun x ↦ ?_
    exact ⟨U n x, ⟨x, rfl⟩, hx n x⟩
  · refine ⟨fun t ↦ ⟨fun ht ↦ ?_, fun ⟨n, _, hn⟩ ↦ ?_⟩⟩
    · obtain ⟨n, hn⟩ := hb x t ht
      refine ⟨n, trivial, ?_⟩
      rintro z ⟨_, ⟨⟨y, rfl⟩, hxy⟩, hz⟩
      exact hn y hxy hz
    · refine mem_of_superset ((hU n x).mem_nhds (hx n x)) (subset_trans ?_ hn)
      exact subset_sUnion_of_subset _ (U n x) subset_rfl ⟨⟨x, rfl⟩, hx n x⟩

end PiBase
