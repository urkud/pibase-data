module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.PSpace
public import PiBase.Properties.PseudocompactSpace

/-!
# T000398: P-space ∧ $T_3$ ∧ Pseudocompact ⇒ Finite
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ∧ $T_3$ ∧ Pseudocompact ⇒ Finite -/
@[pibase topology T000398]
theorem finite_of_pSpace_of_t3Space_of_pseudocompactSpace (X : Type*) [TopologicalSpace X]
    [PSpace X] [T3Space X] [PseudocompactSpace X] :
    Finite X := by
  classical
  by_contra hfin
  rw [not_finite_iff_infinite] at hfin
  obtain ⟨U, hUi, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  have hC : ∀ n, ∃ C, IsClopen C ∧ C.Nonempty ∧ C ⊆ U n := fun n ↦ by
    obtain ⟨x, hx⟩ := (hUi n).nonempty
    obtain ⟨C, hC, hxC, hCU⟩ := PSpace.exists_isClopen_subset ((hUo n).mem_nhds hx)
    exact ⟨C, hC, ⟨x, hxC⟩, hCU⟩
  choose C hCc hCne hCU using hC
  have hCd : ∀ m n y, y ∈ C m → y ∈ C n → m = n := fun m n y hm hn ↦ by
    by_contra hmn
    exact Set.disjoint_left.1 (hUd hmn) (hCU m hm) (hCU n hn)
  let f : X → ℝ := fun y ↦ if h : ∃ n, y ∈ C n then (h.choose : ℝ) else 0
  have hfn : ∀ n y, y ∈ C n → f y = n := fun n y hy ↦ by
    have h : ∃ n, y ∈ C n := ⟨n, hy⟩
    simp only [f]
    rw [dite_eq_left h, hCd _ _ y h.choose_spec hy]
  have hf0 : ∀ y, y ∉ ⋃ n, C n → f y = 0 := fun y hy ↦ by
    simp only [mem_iUnion] at hy
    simp only [f]
    rw [dite_eq_right hy]
  have hlc : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun y ↦ ?_
    by_cases hy : y ∈ ⋃ n, C n
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      exact Filter.mem_of_superset ((hCc n).isOpen.mem_nhds hn) fun z hz ↦
        (hfn n z hz).trans (hfn n y hn).symm
    · refine Filter.mem_of_superset ((PSpace.isClosed_iUnion_countable fun n ↦
        (hCc n).isClosed).isOpen_compl.mem_nhds hy) fun z hz ↦ (hf0 z hz).trans (hf0 y hy).symm
  obtain ⟨B, hB⟩ := PseudocompactSpace.bounded ⟨f, hlc.continuous⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  obtain ⟨y, hy⟩ := hCne n
  have := hB y
  simp only [ContinuousMap.coe_mk, hfn n y hy, Nat.abs_cast] at this
  linarith

end PiBase
