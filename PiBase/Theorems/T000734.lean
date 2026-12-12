module

public import Mathlib
public import PiBase.Properties.Alpha15Space
public import PiBase.Properties.Alpha2Space

/-!
# T000734: $\alpha_{1.5}$ ⇒ $\alpha_2$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Given infinite sets `S i`, one can choose pairwise distinct points `f i ∈ S i`. -/
theorem exists_injective_mem_of_infinite {Y : Type*} (S : ℕ → Set Y) (hS : ∀ i, (S i).Infinite) :
    ∃ f : ℕ → Y, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have key : ∀ (t : ℕ) (s : Finset Y), ∃ y, y ∈ S t ∧ y ∉ s := fun t s =>
    (hS t).exists_notMem_finset s
  choose F hF using key
  let acc : ℕ → Finset Y := fun t => Nat.rec ∅ (fun t s => insert (F t s) s) t
  have hacc : ∀ t, acc (t + 1) = insert (F t (acc t)) (acc t) := fun t => rfl
  refine ⟨fun t => F t (acc t), ?_, fun i => (hF i (acc i)).1⟩
  have hmem : ∀ s t, s < t → F s (acc s) ∈ acc t := by
    intro s t hst
    induction t, hst using Nat.le_induction with
    | base => rw [hacc]; exact Finset.mem_insert_self _ _
    | succ t _ ih => rw [hacc]; exact Finset.mem_insert_of_mem ih
  intro s t hst
  rcases lt_trichotomy s t with h | h | h
  · exact absurd (hmem s t h) (by simpa [hst] using (hF t (acc t)).2)
  · exact h
  · exact absurd (hmem t s h) (by simpa [hst] using (hF s (acc s)).2)

/-- $\alpha_{1.5}$ ⇒ $\alpha_2$ -/
@[pibase topology T000734]
theorem alpha2Space_of_alpha15Space (X : Type*) [TopologicalSpace X] [Alpha15Space X] :
    Alpha2Space X := by
  refine ⟨fun x S hS => ?_⟩
  obtain ⟨g₀, hg₀, hg₀S⟩ := exists_injective_mem_of_infinite
    (fun t : ℕ => S ((Denumerable.eqv (ℕ × ℕ × ℕ)).symm t).1) fun t => (hS _).1
  let g : ℕ × ℕ × ℕ → X := fun p => g₀ (Denumerable.eqv (ℕ × ℕ × ℕ) p)
  have hg : Function.Injective g := hg₀.comp (Denumerable.eqv _).injective
  have hgS : ∀ n m k, g (n, m, k) ∈ S n := by
    intro n m k
    simpa [g] using hg₀S (Denumerable.eqv (ℕ × ℕ × ℕ) (n, m, k))
  let R : ℕ → ℕ → Set X := fun n m => range fun k => g (n, m, k)
  have hRinf : ∀ n m, (R n m).Infinite := fun n m =>
    infinite_range_of_injective fun a b h => by simpa using hg h
  have hRS : ∀ n m, R n m ⊆ S n := by
    rintro n m _ ⟨k, rfl⟩; exact hgS n m k
  have hRconv : ∀ n m, ∀ U ∈ 𝓝 x, (R n m \ U).Finite := fun n m U hU =>
    ((hS n).2.2 U hU).subset (diff_subset_diff_left (hRS n m))
  let P : ℕ → Set X := fun m => ⋃ n ∈ Finset.range (m + 1), R n m
  have hPconv : ∀ m, ConvergesTo (P m) x := by
    intro m
    refine ⟨fun h => hRinf 0 m (h.subset ?_), ?_, fun U hU => ?_⟩
    · exact subset_biUnion_of_mem (u := fun n => R n m) (Finset.mem_range.2 (Nat.succ_pos m))
    · exact (Set.countable_iUnion fun n => (Set.countable_iUnion fun _ =>
        ((hS n).2.1.mono (hRS n m))))
    · have : P m \ U = ⋃ n ∈ Finset.range (m + 1), (R n m \ U) := by
        simp [P, iUnion_diff]
      rw [this]
      exact Set.Finite.biUnion (Finset.range (m + 1)).finite_toSet fun n _ => hRconv n m U hU
  have hdisj : Pairwise fun i j => Disjoint (P i) (P j) := by
    intro i j hij
    refine Set.disjoint_left.2 ?_
    intro y hyi hyj
    simp only [P, mem_iUnion, R, mem_range] at hyi hyj
    obtain ⟨n, -, k, rfl⟩ := hyi
    obtain ⟨n', -, k', hk⟩ := hyj
    have := hg hk
    simp only [Prod.mk.injEq] at this
    exact hij this.2.1.symm
  obtain ⟨T, hTsub, hT, hinf⟩ := Alpha15Space.exists_set x P hPconv hdisj
  have hPS : ∀ m, P m ⊆ ⋃ n, S n := by
    intro m y hy
    simp only [P, mem_iUnion] at hy
    obtain ⟨n, -, hy⟩ := hy
    exact mem_iUnion.2 ⟨n, hRS n m hy⟩
  refine ⟨T, hTsub.trans (iUnion_subset hPS), hT, fun n => ?_⟩
  obtain ⟨m, hm, hmn⟩ := hinf.exists_gt n
  have hsub : R n m ⊆ P m := subset_biUnion_of_mem (u := fun n => R n m)
    (Finset.mem_range.2 (by omega))
  have h1 : (R n m \ T).Finite := hm.subset (diff_subset_diff_left hsub)
  have h2 : (R n m ∩ T).Infinite := by
    intro hfin
    apply hRinf n m
    have : R n m ⊆ (R n m \ T) ∪ (R n m ∩ T) := fun y hy => by
      by_cases h : y ∈ T
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl ⟨hy, h⟩
    exact (h1.union hfin).subset this
  intro hfin
  exact h2 (hfin.subset fun y hy => ⟨hy.2, hRS n m hy.1⟩)

end PiBase
