module

public import Mathlib
public import PiBase.Properties.Common

/-!
# From $\omega$-covers to $k$-covers

Given an $\omega$-cover `𝒰` of `X` and `m : ℕ`, the open sets `W` such that all `m`-tuples of
points of `W` are contained in members of a finite subfamily of `𝒰` form a $k$-cover (unless
`X` itself is such a set). This is the usual "pass to the finite powers" argument.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- Tube lemma for finite powers: if `O` is an open neighborhood of `K^m` for a compact `K`,
then `W^m ⊆ O` for some open `W ⊇ K`. -/
theorem exists_isOpen_univ_pi_subset {m : ℕ} {K : Set X} (hK : IsCompact K)
    {O : Set (Fin m → X)} (hO : IsOpen O) (hKO : univ.pi (fun _ ↦ K) ⊆ O) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ univ.pi (fun _ ↦ W) ⊆ O := by
  induction m with
  | zero => exact ⟨univ, isOpen_univ, subset_univ _, fun f _ ↦ hKO fun i ↦ i.elim0⟩
  | succ m ih =>
    let φ : X × (Fin m → X) → (Fin (m + 1) → X) := fun p ↦ Fin.cons p.1 p.2
    have hφ : Continuous φ :=
      Continuous.finCons (A := fun _ ↦ X) continuous_fst continuous_snd
    obtain ⟨u, v, hu, hv, hKu, hKv, huv⟩ := generalized_tube_lemma hK
      (isCompact_univ_pi fun _ ↦ hK) (hO.preimage hφ) (by
        rintro ⟨x, g⟩ ⟨hx, hg⟩
        refine hKO fun i _ ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa [φ] using hx
        · simpa [φ] using hg j trivial)
    obtain ⟨W', hW', hKW', hW'v⟩ := ih hv hKv
    refine ⟨u ∩ W', hu.inter hW', subset_inter hKu hKW', fun f hf ↦ ?_⟩
    have := huv (mk_mem_prod (hf 0 trivial).1 (hW'v fun i _ ↦ (hf i.succ trivial).2) :
      (f 0, Fin.tail f) ∈ u ×ˢ v)
    simpa [φ, Fin.cons_self_tail] using this

/-- The open sets `W` such that every `m`-tuple of points of `W` lies in a member of some finite
subfamily of `𝒰`. -/
def tupleCover (𝒰 : Set (Set X)) (m : ℕ) : Set (Set X) :=
  {W | IsOpen W ∧ ∃ 𝒮 ⊆ 𝒰, 𝒮.Finite ∧ ∀ f : Fin m → X, range f ⊆ W → ∃ U ∈ 𝒮, range f ⊆ U}

/-- Every compact set is contained in a member of `tupleCover 𝒰 m` if `𝒰` is a family of open
sets such that every finite set is contained in a member of `𝒰`. -/
theorem exists_mem_tupleCover {𝒰 : Set (Set X)} (hU : ∀ U ∈ 𝒰, IsOpen U)
    (hω : ∀ F : Set X, F.Finite → ∃ U ∈ 𝒰, F ⊆ U) (m : ℕ) {K : Set X} (hK : IsCompact K) :
    ∃ W ∈ tupleCover 𝒰 m, K ⊆ W := by
  have hc : IsCompact (univ.pi fun _ : Fin m ↦ K) := isCompact_univ_pi fun _ ↦ hK
  have hopen : ∀ U ∈ 𝒰, IsOpen (univ.pi fun _ : Fin m ↦ U) := fun U hU' ↦
    isOpen_set_pi finite_univ fun _ _ ↦ hU U hU'
  obtain ⟨𝒮, h𝒮, hfin, hcov⟩ := hc.elim_finite_subcover_image hopen (by
    intro f _
    obtain ⟨U, hU', hfU⟩ := hω (range f) (finite_range f)
    exact mem_iUnion₂.2 ⟨U, hU', fun i _ ↦ hfU (mem_range_self i)⟩)
  obtain ⟨W, hW, hKW, hWO⟩ := exists_isOpen_univ_pi_subset hK
    (isOpen_biUnion fun U hU' ↦ hopen U (h𝒮 hU')) hcov
  refine ⟨W, ⟨hW, 𝒮, h𝒮, hfin, fun f hf ↦ ?_⟩, hKW⟩
  obtain ⟨U, hU', hfU⟩ := mem_iUnion₂.1 (hWO fun i _ ↦ hf (mem_range_self i))
  exact ⟨U, hU', range_subset_iff.2 fun i ↦ hfU i trivial⟩

/-- `tupleCover 𝒰 m` is a $k$-cover if `𝒰` is an $\omega$-cover and `X ∉ tupleCover 𝒰 m`. -/
theorem isKCover_tupleCover {𝒰 : Set (Set X)} (h𝒰 : IsOmegaCover 𝒰) (m : ℕ)
    (hu : univ ∉ tupleCover 𝒰 m) : IsKCover (tupleCover 𝒰 m) :=
  ⟨fun _ hW ↦ hW.1, hu, fun _ hK ↦ exists_mem_tupleCover h𝒰.1 h𝒰.2.2 m hK⟩

end PiBase
