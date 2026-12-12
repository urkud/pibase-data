module

public import Mathlib
public import PiBase.Properties.UltraparacompactSpace
public import PiBase.Properties.ZeroDimensionalSpace

/-!
# T000344: Lindelöf ∧ Zero dimensional ⇒ Ultraparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Lindelöf ∧ Zero dimensional ⇒ Ultraparacompact -/
@[pibase topology T000344]
theorem ultraparacompactSpace_of_lindelofSpace_of_zeroDimensionalSpace (X : Type*)
    [TopologicalSpace X] [LindelofSpace X] [ZeroDimensionalSpace X] :
    UltraparacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 ↦ ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, ⟨by simp, by simp [eq_iff_true_of_subsingleton]⟩, by simp [Refines], by simp⟩
  have hb := ZeroDimensionalSpace.isTopologicalBasis (X := X)
  have hU : ∀ x, ∃ U ∈ 𝒰, x ∈ U := fun x ↦ mem_sUnion.1 (h𝒰.2.symm ▸ mem_univ x)
  choose U hU𝒰 hxU using hU
  have hC : ∀ x, ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ U x := fun x ↦ by
    obtain ⟨C, hC, hxC, hCU⟩ := hb.exists_subset_of_mem_open (hxU x) (h𝒰.1 _ (hU𝒰 x))
    exact ⟨C, hC, hxC, hCU⟩
  choose C hCc hxC hCU using hC
  obtain ⟨t, htc, ht⟩ := LindelofSpace.elim_nhds_subcover C
    fun x ↦ (hCc x).isOpen.mem_nhds (hxC x)
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := hX
    have : x ∈ ⋃ y ∈ t, C y := ht ▸ mem_univ x
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 this
    exact ⟨y, hy⟩
  obtain ⟨f, rfl⟩ := htc.exists_eq_range htne
  let D : ℕ → Set X := fun n ↦ C (f n) \ ⋃ i : Fin n, C (f i)
  have hcov : ∀ y, ∃ n, y ∈ C (f n) := fun y ↦ by
    have : y ∈ ⋃ z ∈ range f, C z := ht ▸ mem_univ y
    simpa using this
  refine ⟨range D, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ((hCc _).diff (isClopen_iUnion_of_finite fun i ↦ hCc _)).isOpen
  · refine eq_univ_of_forall fun y ↦ ?_
    classical
    refine mem_sUnion.2 ⟨D (Nat.find (hcov y)), mem_range_self _, Nat.find_spec (hcov y), ?_⟩
    simp only [mem_iUnion, not_exists]
    exact fun i hi ↦ Nat.find_min (hcov y) i.2 hi
  · rintro _ ⟨n, rfl⟩
    exact ⟨U (f n), hU𝒰 _, sdiff_subset.trans (hCU _)⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h ↦ hne (h ▸ rfl)
    wlog h : m < n generalizing m n
    · exact (this n m hne.symm hmn.symm (by omega)).symm
    refine Set.disjoint_left.2 fun y hm hn ↦ hn.2 ?_
    exact mem_iUnion.2 ⟨⟨m, h⟩, hm.1⟩

end PiBase
