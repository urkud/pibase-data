module

public import Mathlib
public import PiBase.Properties.GOSpace

/-!
# T000488: GO-space ∧ Countably compact ⇒ Sequentially compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- GO-space ∧ Countably compact ⇒ Sequentially compact -/
@[pibase topology T000488]
theorem seqCompactSpace_of_goSpace_of_countablyCompactSpace (X : Type*) [TopologicalSpace X]
    [GOSpace X] [CountablyCompactSpace X] :
    SeqCompactSpace X := by
  obtain ⟨_, hb⟩ := GOSpace.exists_order (X := X)
  refine ⟨fun u _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· ≤ ·) u
  set v := u ∘ g
  have hv : ∀ N j k, N ≤ j → j ≤ k → v j ∈ uIcc (v N) (v k) := by
    intro N j k hNj hjk
    rcases hg with hg | hg
    · have hle : ∀ m n, m ≤ n → v m ≤ v n := fun m n hmn ↦
        hmn.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) (hg m n)
      exact Icc_subset_uIcc ⟨hle _ _ hNj, hle _ _ hjk⟩
    · have hle : ∀ m n, m ≤ n → v n ≤ v m := fun m n hmn ↦
        hmn.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (not_le.1 (hg m n h)).le
      exact Icc_subset_uIcc' ⟨hle _ _ hjk, hle _ _ hNj⟩
  obtain ⟨x, -, hx⟩ := (CountablyCompactSpace.isCountablyCompact_univ (E := X)).seq_clusterPt v
    (Eventually.of_forall fun _ ↦ mem_univ _)
  refine ⟨x, mem_univ _, g, g.strictMono, (hb x).tendsto_right_iff.2 fun s ⟨hs, hsc⟩ ↦ ?_⟩
  have hfr := frequently_atTop.1 (mapClusterPt_iff_frequently.1 hx s hs)
  obtain ⟨N, -, hN⟩ := hfr 0
  refine eventually_atTop.2 ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨k, hk, hks⟩ := hfr j
  exact hsc.uIcc_subset hN hks (hv N j k hj hk)


end PiBase
