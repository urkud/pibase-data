module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.HasDispersionPoint
public import PiBase.Properties.CountablyMetacompactSpace
public import PiBase.Properties.WeaklyCountablyCompactSpace
public import PiBase.Spaces.ParticularPointNat

/-!
# Traits of `ParticularPointNat` (S000008)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.ParticularPointNat

/-- Shorthand for the image of `n : ℕ` in `ParticularPointNat`. -/
local notation "⟪" n "⟫" => WithTopology.toTopology (particularPointTopology (0 : ℕ)) n

/-- Open sets of `ParticularPointNat`: a set is open iff it is empty or contains `0`. -/
theorem isOpen_iff {s : Set ParticularPointNat} : IsOpen s ↔ s = ∅ ∨ ⟪0⟫ ∈ s := by
  rw [WithTopology.isOpen_iff]
  change _ = ∅ ∨ 0 ∈ _ ↔ _
  rw [← preimage_empty, (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

theorem isOpen_pair (x : ParticularPointNat) : IsOpen ({⟪0⟫, x} : Set ParticularPointNat) :=
  isOpen_iff.2 (.inr (mem_insert _ _))

/-- A set containing the particular point is preirreducible. -/
theorem isPreirreducible_of_mem {s : Set ParticularPointNat} (hs : ⟪0⟫ ∈ s) :
    IsPreirreducible s := by
  intro u v hu hv ⟨x, hxs, hxu⟩ ⟨y, hys, hyv⟩
  rcases isOpen_iff.1 hu with rfl | hu
  · simp at hxu
  rcases isOpen_iff.1 hv with rfl | hv
  · simp at hyv
  exact ⟨_, hs, hu, hv⟩

instance : DiscreteTopology ({⟪0⟫}ᶜ : Set ParticularPointNat) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  rw [isOpen_induced_iff]
  refine ⟨{⟪0⟫, x.1}, isOpen_pair _, ?_⟩
  ext y
  simp only [mem_preimage, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact absurd h y.2
    · exact Subtype.ext h
  · rintro rfl; exact .inr rfl

/-- S000008 has P000021 false. -/
@[pibase_trait]
theorem not_weaklyCountablyCompactSpace : ¬WeaklyCountablyCompactSpace ParticularPointNat := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_accPt {⟪0⟫}ᶜ (finite_singleton _).infinite_compl
  obtain ⟨y, ⟨hyU, hyA⟩, hyx⟩ :=
    accPt_iff_nhds.1 hx _ ((isOpen_pair x).mem_nhds (mem_insert_of_mem _ rfl))
  rcases hyU with rfl | rfl
  · exact hyA rfl
  · exact hyx rfl

/-- S000008 has P000033 false. -/
@[pibase_trait]
theorem not_countablyMetacompactSpace : ¬CountablyMetacompactSpace ParticularPointNat := by
  intro h
  have hcov : IsOpenSetCover (range fun n : ℕ ↦ ({⟪0⟫, ⟪n⟫} : Set ParticularPointNat)) := by
    refine ⟨?_, eq_univ_of_forall fun x ↦ ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact isOpen_pair _
    · obtain ⟨n, rfl⟩ := WithTopology.toTopology_surjective _ x
      exact mem_sUnion.2 ⟨_, ⟨n, rfl⟩, mem_insert_of_mem _ rfl⟩
  obtain ⟨𝒱, ⟨hVo, hVcov⟩, hVref, hVfin⟩ := h.exists_refinement _ hcov (countable_range _)
  have hmem (x : ParticularPointNat) : ∃ V ∈ 𝒱, x ∈ V := mem_sUnion.1 (hVcov ▸ mem_univ x)
  choose V hV𝒱 hxV using hmem
  have key (n : ℕ) : V ⟪n + 1⟫ ⊆ {⟪0⟫, ⟪n + 1⟫} := by
    obtain ⟨_, ⟨m, rfl⟩, hsub⟩ := hVref _ (hV𝒱 ⟪n + 1⟫)
    have hm := hsub (hxV ⟪n + 1⟫)
    simp only [mem_insert_iff, mem_singleton_iff, WithTopology.toTopology_inj] at hm
    rcases hm with hm | rfl
    · omega
    · exact hsub
  have hp (n : ℕ) : ⟪0⟫ ∈ V ⟪n + 1⟫ :=
    (isOpen_iff.1 (hVo _ (hV𝒱 _))).resolve_left (nonempty_of_mem (hxV _)).ne_empty
  refine (hVfin ⟪0⟫).not_infinite <| infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ V ⟪n + 1⟫) (fun a b hab ↦ ?_) fun n ↦ ⟨hV𝒱 _, hp n⟩
  have hb : ⟪b + 1⟫ ∈ V ⟪a + 1⟫ := by
    simp only at hab
    rw [hab]
    exact hxV _
  have := key a hb
  simp only [mem_insert_iff, mem_singleton_iff, WithTopology.toTopology_inj] at this
  omega

/-- S000008 has P000045. -/
@[pibase_trait]
theorem hasDispersionPoint : HasDispersionPoint ParticularPointNat where
  isPreconnected_univ := (isPreirreducible_of_mem (mem_univ _)).isPreconnected
  exists_dispersionPoint := ⟨⟪0⟫, inferInstance⟩

/-- S000008 has P000089. -/
@[pibase_trait]
theorem fixedPointProperty : FixedPointProperty ParticularPointNat where
  exists_fixed f := by
    by_cases h : f ⟪0⟫ = ⟪0⟫
    · exact ⟨_, h⟩
    refine ⟨f ⟪0⟫, ?_⟩
    have hU := (isOpen_pair (f (f ⟪0⟫))).preimage f.continuous
    have : ⟪0⟫ ∈ f ⁻¹' {⟪0⟫, f (f ⟪0⟫)} :=
      (isOpen_iff.1 hU).resolve_left
        (Set.nonempty_of_mem (show f ⟪0⟫ ∈ f ⁻¹' _ from mem_insert_of_mem _ rfl)).ne_empty
    rcases this with h' | h'
    · exact absurd h' h
    · exact h'.symm

/-- S000008 has P000090. -/
@[pibase_trait]
theorem alexandrovDiscrete : AlexandrovDiscrete ParticularPointNat where
  isOpen_sInter S hS := by
    by_cases h : ∅ ∈ S
    · exact isOpen_iff.2 (.inl (sInter_eq_empty_iff.2 fun _ ↦ ⟨∅, h, id⟩))
    · exact isOpen_iff.2 (.inr fun s hs ↦ (isOpen_iff.1 (hS s hs)).resolve_left
        fun h' ↦ h (h' ▸ hs))

/-- S000008 has P000126. -/
@[pibase_trait]
theorem doorSpace : DoorSpace ParticularPointNat where
  isOpen_or_isClosed s := by
    by_cases h : ⟪0⟫ ∈ s
    · exact .inl (isOpen_iff.2 (.inr h))
    · exact .inr ⟨isOpen_iff.2 (.inr h)⟩

/-- S000008 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite ParticularPointNat where
  toCountable := Countable.of_equiv _ (WithTopology.equiv ℕ _).symm

/-- S000008 has P000205 false. -/
@[pibase_trait]
theorem not_cutPointSpace : ¬CutPointSpace ParticularPointNat := fun h ↦
  h.not_isPreconnected ⟪1⟫ (isPreirreducible_of_mem fun h ↦ by
    simp at h).isPreconnected

end PiBase.ParticularPointNat
