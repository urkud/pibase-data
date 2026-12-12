module

public import Mathlib
public import PiBase.Lemmas.CountableCover
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.CountablyParacompactSpace

/-!
# T000389: Countably metacompact ∧ Normal ⇒ Countably paracompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably metacompact ∧ Normal ⇒ Countably paracompact -/
@[pibase topology T000389]
theorem countablyParacompactSpace_of_countablyMetacompactSpace_of_normalSpace (X : Type*)
    [TopologicalSpace X] [CountablyMetacompactSpace X] [NormalSpace X] :
    CountablyParacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨∅, ⟨by simp, by simp [eq_iff_true_of_subsingleton]⟩, by simp [Refines],
      fun x ↦ isEmptyElim x⟩
  | inr _ =>
  obtain ⟨U, rfl⟩ := h𝒰.exists_eq_range hc
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ h𝒰.1 _ (mem_range_self n)
  have hcov : ⋃ n, U n = univ := by rw [← sUnion_range]; exact h𝒰.2
  -- the closed sets `F n = (⋃ k ≤ n, U k)ᶜ`
  let F : ℕ → Set X := fun n ↦ (⋃ k ≤ n, U k)ᶜ
  have hFc : ∀ n, IsClosed (F n) := fun n ↦
    (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hUo k).isClosed_compl
  have hFanti : ∀ {m n}, m ≤ n → F n ⊆ F m := fun hmn x hx h ↦ hx (by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨j, hj.trans hmn, hxj⟩)
  have hFnot : ∀ x, ∃ j, x ∉ F j := fun x ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
    exact ⟨j, fun h ↦ h (mem_iUnion₂.2 ⟨j, le_rfl, hj⟩)⟩
  -- a point-finite refinement of the cover by the complements of `F n`
  obtain ⟨𝒱, ⟨h𝒱o, h𝒱cov⟩, h𝒱r, h𝒱pf⟩ := CountablyMetacompactSpace.exists_refinement
    (range fun n ↦ (F n)ᶜ)
    ⟨forall_mem_range.2 fun n ↦ (hFc n).isOpen_compl, by
      refine eq_univ_of_forall fun x ↦ ?_
      obtain ⟨j, hj⟩ := hFnot x
      exact mem_sUnion.2 ⟨_, mem_range_self j, hj⟩⟩ (countable_range _)
  let G : ℕ → Set X := fun n ↦ ⋃₀ {V ∈ 𝒱 | (V ∩ F n).Nonempty}
  have hGo : ∀ n, IsOpen (G n) := fun n ↦ isOpen_sUnion fun V hV ↦ h𝒱o V hV.1
  have hFG : ∀ n, F n ⊆ G n := fun n x hx ↦ by
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (h𝒱cov ▸ mem_univ x)
    exact mem_sUnion.2 ⟨V, ⟨hV, x, hxV, hx⟩, hxV⟩
  have hGnot : ∀ x, ∃ j, x ∉ G j := by
    intro x
    by_contra! h
    have h' : ∀ n, ∃ V : {V ∈ 𝒱 | x ∈ V}, ((V : Set X) ∩ F n).Nonempty := fun n ↦ by
      obtain ⟨V, ⟨hV, hVF⟩, hxV⟩ := mem_sUnion.1 (h n)
      exact ⟨⟨V, hV, hxV⟩, hVF⟩
    choose g hg using h'
    have : Finite {V ∈ 𝒱 | x ∈ V} := (h𝒱pf x).to_subtype
    obtain ⟨V, hVi⟩ := Finite.exists_infinite_fiber g
    obtain ⟨_, ⟨m, rfl⟩, hVm⟩ := h𝒱r V V.2.1
    obtain ⟨n, hn, hnm⟩ := (Set.infinite_coe_iff.1 hVi).exists_gt m
    obtain ⟨y, hyV, hyF⟩ := hg n
    rw [show g n = V from hn] at hyV
    exact hVm hyV (hFanti hnm.le hyF)
  -- shrink using normality
  have hW : ∀ n, ∃ W, IsOpen W ∧ F n ⊆ W ∧ closure W ⊆ G n := fun n ↦
    normal_exists_closure_subset (hFc n) (hGo n) (hFG n)
  choose W hWo hFW hWG using hW
  let H : ℕ → Set X := fun n ↦ ⋂ k ≤ n, W k
  have hHo : ∀ n, IsOpen (H n) := fun n ↦ (finite_Iic n).isOpen_biInter fun k _ ↦ hWo k
  have hUH : ∀ n, (⋃ k ≤ n, U k)ᶜ ⊆ H n := fun n x hx ↦
    mem_iInter₂.2 fun k hk ↦ hFW k (hFanti hk hx)
  obtain ⟨V, hVo, hVcov, hVU, hVH⟩ := exists_seq_refinement_subset U H hUo hcov hHo hUH
  have hlf : LocallyFinite V := by
    intro x
    obtain ⟨j, hj⟩ := hGnot x
    refine ⟨(closure (W j))ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun h ↦ hj (hWG j h),
      (finite_Iic j).subset ?_⟩
    rintro n ⟨y, hyV, hyW⟩
    refine mem_Iic.2 (by_contra fun hn ↦ hyW ?_)
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact subset_closure (mem_iInter₂.1 (hVH n' hyV) j (by omega))
  exact ⟨range V, ⟨forall_mem_range.2 hVo, by rw [sUnion_range]; exact hVcov⟩,
    forall_mem_range.2 fun n ↦ ⟨U n, mem_range_self n, hVU n⟩, hlf.on_range⟩

end PiBase
