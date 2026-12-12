module

public import Mathlib
public import PiBase.Properties.CorsonCompactSpace

/-!
# T000215: Corson compact ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In `Γ → ℝ`, if `q` and all points of `B` have countable support and `q ∈ closure B`, then
some sequence in `B` converges to `q`. -/
lemma exists_seq_of_mem_closure_of_countable_support {Γ : Type*} {B : Set (Γ → ℝ)}
    {q : Γ → ℝ} (hB : ∀ b ∈ B, (Function.support b).Countable)
    (hq : (Function.support q).Countable) (hqB : q ∈ closure B) :
    ∃ u : ℕ → Γ → ℝ, (∀ n, u n ∈ B) ∧ Tendsto u atTop (𝓝 q) := by
  have step : ∀ S : Set Γ, S.Countable → ∃ u : ℕ → Γ → ℝ, (∀ k, u k ∈ B) ∧
      Tendsto (fun k (i : S) ↦ u k i) atTop (𝓝 fun i : S ↦ q i) := by
    intro S hS
    have := hS.to_subtype
    let r : (Γ → ℝ) → (S → ℝ) := fun y i ↦ y i
    have hr : Continuous r := continuous_pi fun i ↦ continuous_apply _
    obtain ⟨v, hv, hvlim⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _
      (map_mem_closure hr hqB (mapsTo_image r B))
    choose u hu hru using hv
    refine ⟨u, hu, ?_⟩
    have : (fun k (i : S) ↦ u k i) = v := funext fun k ↦ hru k
    rw [this]
    exact hvlim
  choose! g hgB hglim using step
  let S : ℕ → Set Γ := fun n ↦
    Nat.rec (Function.support q) (fun _ T ↦ T ∪ ⋃ k, Function.support (g T k)) n
  have hSs : ∀ n, S (n + 1) = S n ∪ ⋃ k, Function.support (g (S n) k) := fun n ↦ rfl
  have hSc : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact hq
    | succ n ih => rw [hSs]; exact ih.union (countable_iUnion fun k ↦ hB _ (hgB _ ih k))
  have hmono : Monotone S :=
    monotone_nat_of_le_succ fun n ↦ by rw [hSs n]; exact subset_union_left
  set T := ⋃ n, S n
  have hgT : ∀ n k, Function.support (g (S n) k) ⊆ T := fun n k x hx ↦
    mem_iUnion.2 ⟨n + 1, by rw [hSs]; exact Or.inr (mem_iUnion.2 ⟨k, hx⟩)⟩
  have hqT : Function.support q ⊆ T := fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩
  let D := range fun nk : ℕ × ℕ ↦ g (S nk.1) nk.2
  have hDB : D ⊆ B := by rintro _ ⟨⟨n, k⟩, rfl⟩; exact hgB _ (hSc n) k
  have hqD : q ∈ closure D := by
    rw [mem_closure_iff_nhds]
    intro U hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, t, ht, hIt⟩ := hU
    have hev : ∀ᶠ n in atTop, ∀ i ∈ I ∩ T, i ∈ S n := by
      rw [Filter.eventually_all_finite (hI.inter_of_left T)]
      rintro i ⟨-, hi⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hi
      exact eventually_atTop.2 ⟨n, fun m hm ↦ hmono hm hn⟩
    obtain ⟨N, hN⟩ := hev.exists
    have hlimN := hglim (S N) (hSc N)
    have hev2 : ∀ᶠ k in atTop, ∀ i ∈ I ∩ T, g (S N) k i ∈ t i := by
      rw [Filter.eventually_all_finite (hI.inter_of_left T)]
      intro i hi
      exact (((continuous_apply (⟨i, hN i hi⟩ : S N)).tendsto _).comp hlimN) (ht i)
    obtain ⟨k, hk⟩ := hev2.exists
    refine ⟨g (S N) k, hIt fun i hi ↦ ?_, ⟨(N, k), rfl⟩⟩
    by_cases hiT : i ∈ T
    · exact hk i ⟨hi, hiT⟩
    · have h1 : g (S N) k i = 0 := Function.notMem_support.1 fun h ↦ hiT (hgT N k h)
      have h2 : q i = 0 := Function.notMem_support.1 fun h ↦ hiT (hqT h)
      rw [h1, ← h2]
      exact mem_of_mem_nhds (ht i)
  have hTc : T.Countable := countable_iUnion hSc
  have := hTc.to_subtype
  let r : (Γ → ℝ) → (T → ℝ) := fun y i ↦ y i
  have hr : Continuous r := continuous_pi fun i ↦ continuous_apply _
  obtain ⟨v, hv, hvlim⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _
    (map_mem_closure hr hqD (mapsTo_image r D))
  choose u huD hru using hv
  refine ⟨u, fun n ↦ hDB (huD n), tendsto_pi_nhds.2 fun i ↦ ?_⟩
  by_cases hiT : i ∈ T
  · have := ((continuous_apply (⟨i, hiT⟩ : T)).tendsto _).comp hvlim
    convert this using 1
    funext n
    simp [← hru n, r]
  · have hsupp : ∀ y ∈ D, y i = 0 := by
      rintro _ ⟨⟨n, k⟩, rfl⟩
      exact Function.notMem_support.1 fun h ↦ hiT (hgT n k h)
    rw [Function.notMem_support.1 fun h ↦ hiT (hqT h)]
    simp only [hsupp _ (huD _)]
    exact tendsto_const_nhds


/-- Corson compact ⇒ Fréchet Urysohn -/
@[pibase topology T000215]
theorem frechetUrysohnSpace_of_corsonCompactSpace (X : Type*) [TopologicalSpace X]
    [CorsonCompactSpace X] :
    FrechetUrysohnSpace X := by
  obtain ⟨Γ, f, hf, hsupp⟩ := CorsonCompactSpace.exists_embedding (X := X)
  refine ⟨fun A p hp ↦ ?_⟩
  obtain ⟨u, hu, hlim⟩ := exists_seq_of_mem_closure_of_countable_support (B := f '' A)
    (q := f p) (by rintro _ ⟨x, -, rfl⟩; exact hsupp x) (hsupp p)
    (map_mem_closure hf.continuous hp (mapsTo_image f A))
  choose x hxA hfx using hu
  refine ⟨x, hxA, hf.isInducing.tendsto_nhds_iff.2 ?_⟩
  have : f ∘ x = u := funext hfx
  rw [this]
  exact hlim


end PiBase
