module

public import Mathlib
public import PiBase.Properties.KOmega3Space

/-!
# T000507: $k_{\omega,3}$-space ⇒ $T_4$

Given disjoint closed `A` and `B`, we construct inductively increasing sets `U n`, `V n`, relatively
open in `K n`, with `A ∩ K n ⊆ U (n + 1)`, `B ∩ K n ⊆ V (n + 1)`, and disjoint closures, using
normality of the compact Hausdorff spaces `K n`. The unions are the required open sets.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Separation step: disjoint closed sets inside a closed compact Hausdorff subset `L` are covered
by open sets whose traces on `L` have disjoint closures. -/
theorem exists_open_disjoint_closure_inter {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsClosed L) (hLc : IsCompact L) [T2Space L] {C D : Set X} (hC : IsClosed C)
    (hD : IsClosed D) (hCL : C ⊆ L) (hDL : D ⊆ L) (hCD : Disjoint C D) :
    ∃ O P, IsOpen O ∧ IsOpen P ∧ C ⊆ O ∧ D ⊆ P ∧
      Disjoint (closure (O ∩ L)) (closure (P ∩ L)) := by
  have : CompactSpace L := isCompact_iff_compactSpace.mp hLc
  have hC' : IsClosed ((↑) ⁻¹' C : Set L) := hC.preimage continuous_subtypeVal
  have hD' : IsClosed ((↑) ⁻¹' D : Set L) := hD.preimage continuous_subtypeVal
  obtain ⟨u, hu, hCu, hu'⟩ := normal_exists_closure_subset hC' hD'.isOpen_compl
    (fun x hx hxD ↦ hCD.ne_of_mem hx hxD rfl)
  obtain ⟨v, hv, hDv, hv'⟩ := normal_exists_closure_subset hD' isClosed_closure.isOpen_compl
    (fun x hx hxu ↦ hu' hxu hx)
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨P, hP, rfl⟩ := isOpen_induced_iff.mp hv
  refine ⟨O, P, hO, hP, fun x hx ↦ hCu (show (⟨x, hCL hx⟩ : L) ∈ _ from hx),
    fun x hx ↦ hDv (show (⟨x, hDL hx⟩ : L) ∈ _ from hx), ?_⟩
  have hce := hL.isClosedEmbedding_subtypeVal
  rw [inter_comm O, inter_comm P, ← Subtype.image_preimage_coe, ← Subtype.image_preimage_coe,
    hce.closure_image_eq, hce.closure_image_eq, disjoint_image_iff Subtype.val_injective]
  exact disjoint_left.mpr fun x hx hxv ↦ hv' hxv hx

/-- $k_{\omega,3}$-space ⇒ $T_4$ -/
@[pibase topology T000507]
theorem t4Space_of_kOmega3Space (X : Type*) [TopologicalSpace X] [KOmega3Space X] :
    T4Space X := by
  obtain ⟨K, hm, hK, hcov, hcoh⟩ := KOmega3Space.exists_seq (X := X)
  have hKc : ∀ n, IsCompact (K n) := fun n ↦ (hK n).1
  have hKT : ∀ n, T2Space (K n) := fun n ↦ (hK n).2
  have hmem : ∀ x, ∃ n, x ∈ K n := fun x ↦ by
    have : x ∈ ⋃₀ range K := hcov ▸ mem_univ x
    obtain ⟨_, ⟨n, rfl⟩, hx⟩ := this
    exact ⟨n, hx⟩
  -- closedness via coherence
  have hclosed : ∀ s : Set X, (∀ m, IsCompact (s ∩ K m)) → IsClosed s := by
    intro s hs
    refine hcoh.isClosed_iff.mpr ?_
    rintro _ ⟨m, rfl⟩
    have := hKT m
    refine IsCompact.isClosed ?_
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_comm]
    exact hs m
  have hKcl : ∀ n, IsClosed (K n) := fun n ↦ hclosed _ fun m ↦ by
    rcases le_total n m with h | h
    · rw [inter_eq_left.mpr (hm h)]; exact hKc n
    · rw [inter_eq_right.mpr (hm h)]; exact hKc m
  have : T1Space X := ⟨fun x ↦ hclosed _ fun m ↦
    (subsingleton_singleton.anti inter_subset_left).isCompact⟩
  refine { normal := fun A B hA hB hAB ↦ ?_ }
  -- the step function
  have hstep : ∀ (L U V : Set X), ∃ O P : Set X,
      (IsClosed L ∧ IsCompact L ∧ T2Space L ∧ U ⊆ L ∧ V ⊆ L ∧
        Disjoint (closure U) (closure V) ∧ Disjoint (closure U) B ∧
        Disjoint (closure V) A) →
      IsOpen O ∧ IsOpen P ∧ closure U ∪ (A ∩ L) ⊆ O ∧ closure V ∪ (B ∩ L) ⊆ P ∧
        Disjoint (closure (O ∩ L)) (closure (P ∩ L)) := by
    intro L U V
    by_cases h : IsClosed L ∧ IsCompact L ∧ T2Space L ∧ U ⊆ L ∧ V ⊆ L ∧
        Disjoint (closure U) (closure V) ∧ Disjoint (closure U) B ∧ Disjoint (closure V) A
    · obtain ⟨hLc, hLk, hLT, hUL, hVL, h1, h2, h3⟩ := h
      obtain ⟨O, P, hO⟩ := exists_open_disjoint_closure_inter hLc hLk
        (isClosed_closure.union (hA.inter hLc)) (isClosed_closure.union (hB.inter hLc))
        (union_subset (closure_minimal hUL hLc) inter_subset_right)
        (union_subset (closure_minimal hVL hLc) inter_subset_right)
        (by
          refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h1, ?_⟩,
            disjoint_union_right.mpr ⟨?_, ?_⟩⟩
          · exact h2.mono_right inter_subset_left
          · exact (h3.mono_right inter_subset_left).symm
          · exact (hAB.mono inter_subset_left inter_subset_left))
      exact ⟨O, P, fun _ ↦ hO⟩
    · exact ⟨∅, ∅, fun h' ↦ absurd h' h⟩
  choose O P hOP using hstep
  let T : ℕ → Set X × Set X := fun n ↦ Nat.rec (∅, ∅)
    (fun k p ↦ (O (K k) p.1 p.2 ∩ K k, P (K k) p.1 p.2 ∩ K k)) n
  have hT0 : T 0 = (∅, ∅) := rfl
  have hTs : ∀ k, T (k + 1) = (O (K k) (T k).1 (T k).2 ∩ K k, P (K k) (T k).1 (T k).2 ∩ K k) :=
    fun k ↦ rfl
  -- invariant
  have inv : ∀ n, (T n).1 ⊆ K n ∧ (T n).2 ⊆ K n ∧
      Disjoint (closure (T n).1) (closure (T n).2) ∧ Disjoint (closure (T n).1) B ∧
      Disjoint (closure (T n).2) A := by
    intro n
    induction n with
    | zero => simp [hT0]
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih
      obtain ⟨-, -, hCO, hDP, hdisj⟩ := hOP (K k) (T k).1 (T k).2
        ⟨hKcl k, hKc k, hKT k, h1, h2, h3, h4, h5⟩
      rw [hTs]
      refine ⟨inter_subset_right.trans (hm k.le_succ), inter_subset_right.trans (hm k.le_succ),
        hdisj, ?_, ?_⟩
      · refine disjoint_left.mpr fun x hx hxB ↦ ?_
        have hxK : x ∈ K k := closure_minimal inter_subset_right (hKcl k) hx
        exact hdisj.ne_of_mem hx (subset_closure ⟨hDP (Or.inr ⟨hxB, hxK⟩), hxK⟩) rfl
      · refine disjoint_left.mpr fun x hx hxA ↦ ?_
        have hxK : x ∈ K k := closure_minimal inter_subset_right (hKcl k) hx
        exact hdisj.ne_of_mem (subset_closure ⟨hCO (Or.inr ⟨hxA, hxK⟩), hxK⟩) hx rfl
  have hspec : ∀ k, IsOpen (O (K k) (T k).1 (T k).2) ∧ IsOpen (P (K k) (T k).1 (T k).2) ∧
      closure (T k).1 ∪ (A ∩ K k) ⊆ O (K k) (T k).1 (T k).2 ∧
      closure (T k).2 ∪ (B ∩ K k) ⊆ P (K k) (T k).1 (T k).2 ∧
      Disjoint (closure (O (K k) (T k).1 (T k).2 ∩ K k))
        (closure (P (K k) (T k).1 (T k).2 ∩ K k)) := fun k ↦
    hOP _ _ _ ⟨hKcl k, hKc k, hKT k, (inv k).1, (inv k).2.1, (inv k).2.2⟩
  have hmono1 : Monotone fun n ↦ (T n).1 := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hTs]
    exact fun x hx ↦ ⟨(hspec k).2.2.1 (Or.inl (subset_closure hx)), (inv k).1 hx⟩
  have hmono2 : Monotone fun n ↦ (T n).2 := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    rw [hTs]
    exact fun x hx ↦ ⟨(hspec k).2.2.2.1 (Or.inl (subset_closure hx)), (inv k).2.1 hx⟩
  -- openness of the unions
  have hopen : ∀ (Q : ℕ → Set X) (W : ℕ → Set X), Monotone W → (∀ k, IsOpen (Q k)) →
      (∀ k, W (k + 1) = Q k ∩ K k) → IsOpen (⋃ n, W n) := by
    intro Q W hW hQ hWQ
    refine hcoh.isOpen_of_forall_induced _ ?_
    rintro _ ⟨m, rfl⟩
    have : ((↑) ⁻¹' ⋃ n, W n : Set (K m)) = ⋃ k, (↑) ⁻¹' Q (k + m) := by
      ext ⟨x, hx⟩
      simp only [mem_preimage, mem_iUnion]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have : x ∈ W (n + m + 1) := hW (by omega) hn
        rw [hWQ] at this
        exact this.1
      · rintro ⟨k, hk⟩
        exact ⟨k + m + 1, by rw [hWQ]; exact ⟨hk, hm (by omega) hx⟩⟩
    rw [this]
    exact isOpen_iUnion fun k ↦ (hQ (k + m)).preimage continuous_subtypeVal
  refine ⟨⋃ n, (T n).1, ⋃ n, (T n).2,
    hopen _ _ hmono1 (fun k ↦ (hspec k).1) (fun k ↦ by rw [hTs]),
    hopen _ _ hmono2 (fun k ↦ (hspec k).2.1) (fun k ↦ by rw [hTs]), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := hmem x
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [hTs]
    exact ⟨(hspec n).2.2.1 (Or.inr ⟨hx, hn⟩), hn⟩
  · intro x hx
    obtain ⟨n, hn⟩ := hmem x
    refine mem_iUnion.mpr ⟨n + 1, ?_⟩
    rw [hTs]
    exact ⟨(hspec n).2.2.2.1 (Or.inr ⟨hx, hn⟩), hn⟩
  · refine disjoint_left.mpr fun x hx hx' ↦ ?_
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hx'
    exact (inv (max a b)).2.2.1.ne_of_mem (subset_closure (hmono1 (le_max_left a b) ha))
      (subset_closure (hmono2 (le_max_right a b) hb)) rfl

end PiBase
