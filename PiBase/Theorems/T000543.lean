module

public import Mathlib
public import PiBase.Properties.CountablyParacompactSpace
public import PiBase.Properties.ShrinkingSpace
public import PiBase.Lemmas.CountableCover

/-!
# T000543: Shrinking ⇒ Countably paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Shrinking ⇒ Countably paracompact -/
@[pibase topology T000543]
theorem countablyParacompactSpace_of_shrinkingSpace (X : Type*) [TopologicalSpace X]
    [ShrinkingSpace X] :
    CountablyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨∅, ⟨by simp, by simp [eq_iff_true_of_subsingleton]⟩, by simp [Refines],
      fun x ↦ isEmptyElim x⟩
  | inr _ =>
  obtain ⟨U, rfl⟩ := h𝒰.exists_eq_range hc
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ h𝒰.1 _ (mem_range_self n)
  have hcov : ⋃ n, U n = univ := by rw [← sUnion_range]; exact h𝒰.2
  let W : ℕ → Set X := fun n ↦ ⋃ k ≤ n, U k
  obtain ⟨V, hV, hVcov⟩ := ShrinkingSpace.exists_shrinking (ULift ℕ) (fun n ↦ W n.down)
    (fun n ↦ isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hUo k) (by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
      exact mem_iUnion.2 ⟨⟨j⟩, mem_iUnion₂.2 ⟨j, le_rfl, hj⟩⟩)
  let G : ℕ → Set X := fun n ↦ U n ∩ (⋃ k < n, closure (V ⟨k⟩))ᶜ
  have hGo : ∀ n, IsOpen (G n) := fun n ↦ (hUo n).inter
    ((finite_Iio n).isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have hGcov : ⋃ n, G n = univ := by
    classical
    refine eq_univ_of_forall fun x ↦ ?_
    have hex : ∃ n, x ∈ U n := mem_iUnion.1 (hcov ▸ mem_univ x)
    refine mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro k hk hxk
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 ((hV ⟨k⟩).2 hxk)
    exact Nat.find_min hex (lt_of_le_of_lt hj hk) hxj
  have hlf : LocallyFinite G := by
    intro x
    obtain ⟨⟨m⟩, hm⟩ := mem_iUnion.1 (hVcov ▸ mem_univ x)
    refine ⟨V ⟨m⟩, (hV ⟨m⟩).1.mem_nhds hm, (finite_Iic m).subset ?_⟩
    rintro n ⟨y, hyG, hyV⟩
    refine mem_Iic.2 (le_of_not_gt fun hn ↦ hyG.2 ?_)
    exact mem_iUnion₂.2 ⟨m, hn, subset_closure hyV⟩
  exact ⟨range G, ⟨forall_mem_range.2 hGo, by rw [sUnion_range]; exact hGcov⟩,
    forall_mem_range.2 fun n ↦ ⟨U n, mem_range_self n, inter_subset_left⟩, hlf.on_range⟩

end PiBase
