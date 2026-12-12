module

public import Mathlib
public import PiBase.Lemmas.CountableCover
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.GDeltaSpace

/-!
# T000388: $G_\delta$ space ⇒ Countably metacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $G_\delta$ space ⇒ Countably metacompact -/
@[pibase topology T000388]
theorem countablyMetacompactSpace_of_gDeltaSpace (X : Type*) [TopologicalSpace X] [GDeltaSpace X] :
    CountablyMetacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 hc ↦ ?_⟩
  cases isEmpty_or_nonempty X with
  | inl _ => exact ⟨∅, ⟨by simp, by simp [eq_iff_true_of_subsingleton]⟩, by simp [Refines],
      fun x ↦ isEmptyElim x⟩
  | inr _ =>
  obtain ⟨U, rfl⟩ := h𝒰.exists_eq_range hc
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ h𝒰.1 _ (mem_range_self n)
  have hcov : ⋃ n, U n = univ := by rw [← sUnion_range]; exact h𝒰.2
  have hG : ∀ n, ∃ G : ℕ → Set X, (∀ m, IsOpen (G m)) ∧ (⋃ k ≤ n, U k)ᶜ = ⋂ m, G m := fun n ↦
    isGδ_iff_eq_iInter_nat.1 (GDeltaSpace.isGδ _
      (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦ hUo k).isClosed_compl)
  choose G hGo hGeq using hG
  let H : ℕ → Set X := fun n ↦ ⋂ k ≤ n, ⋂ m ≤ n, G k m
  have hHo : ∀ n, IsOpen (H n) := fun n ↦
    (finite_Iic n).isOpen_biInter fun k _ ↦ (finite_Iic n).isOpen_biInter fun m _ ↦ hGo k m
  have hUH : ∀ n, (⋃ k ≤ n, U k)ᶜ ⊆ H n := by
    intro n x hx
    simp only [H, mem_iInter]
    intro k hk m _
    have : x ∈ (⋃ j ≤ k, U j)ᶜ := fun h ↦ hx (by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨j, hj.trans hk, hxj⟩)
    rw [hGeq k] at this
    exact mem_iInter.1 this m
  obtain ⟨V, hVo, hVcov, hVU, hVH⟩ := exists_seq_refinement_subset U H hUo hcov hHo hUH
  refine ⟨range V, ⟨forall_mem_range.2 hVo, by rw [sUnion_range]; exact hVcov⟩,
    forall_mem_range.2 fun n ↦ ⟨U n, mem_range_self n, hVU n⟩, fun x ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov ▸ mem_univ x)
  have hxF : x ∉ ⋂ m, G j m := by
    rw [← hGeq j]
    exact fun h ↦ h (mem_iUnion₂.2 ⟨j, le_rfl, hj⟩)
  obtain ⟨m, hm⟩ : ∃ m, x ∉ G j m := by simpa using hxF
  refine ((finite_Iic (max j m)).image V).subset ?_
  rintro _ ⟨⟨n, rfl⟩, hxn⟩
  refine ⟨n, mem_Iic.2 ?_, rfl⟩
  by_contra! hn
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have := hVH n' hxn
  simp only [H, mem_iInter] at this
  exact hm (this j (by omega) m (by omega))

end PiBase
