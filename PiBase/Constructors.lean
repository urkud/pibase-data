module

public import Mathlib

/-!
# Reusable topology constructors for the pi-base spaces

This file collects a handful of topology constructors that are used repeatedly
when formalizing the spaces catalogued in the [pi-base](https://topology.pi-base.org)
database (the `spaces/*/README.md` files).

None of these constructors require proofs of any topological *properties*; they
merely package the data of a topology so that the individual space definitions
stay short and readable.
-/

@[expose] public section

namespace PiBase

open Set

/-- The **particular point topology** with distinguished point `p`:
a set is open iff it is empty or contains `p`. -/
@[instance_reducible]
def particularPointTopology {X : Type*} (p : X) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ p ∈ U
  isOpen_univ := Or.inr (Set.mem_univ p)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · left; simp
    · rcases ht with rfl | ht
      · left; simp
      · exact Or.inr ⟨hs, ht⟩
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, p ∈ s
    · obtain ⟨s, hsS, hps⟩ := h
      exact Or.inr ⟨s, hsS, hps⟩
    · push Not at h
      left
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [Set.mem_sUnion] at hx
      obtain ⟨s, hsS, hxs⟩ := hx
      rcases hS s hsS with rfl | hps
      · exact absurd hxs (by simp)
      · exact h s hsS hps

/-- The **excluded point topology** with distinguished point `p`:
a set is open iff it is the whole space or does not contain `p`. -/
@[instance_reducible]
def excludedPointTopology {X : Type*} (p : X) : TopologicalSpace X where
  IsOpen U := U = univ ∨ p ∉ U
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa using ht
    · rcases ht with rfl | ht
      · simp [hs]
      · right; exact fun h => hs h.1
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s = univ
    · obtain ⟨s, hsS, rfl⟩ := h
      left
      exact Set.eq_univ_of_univ_subset (subset_sUnion_of_mem hsS)
    · push Not at h
      right
      rw [Set.mem_sUnion]
      push Not
      intro s hsS
      rcases hS s hsS with heq | hps'
      · exact absurd heq (h s hsS)
      · exact hps'

/-- The **cofinite topology**: a set is open iff it is empty or has finite complement. -/
@[instance_reducible]
def cofiniteTopology (X : Type*) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · left; simp
    · rcases ht with rfl | ht
      · left; simp
      · right
        rw [Set.compl_inter]
        exact hs.union ht
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hne⟩ := h
      right
      have hsfin : sᶜ.Finite := (hS s hsS).resolve_left hne
      apply hsfin.subset
      rw [Set.compl_subset_compl]
      exact subset_sUnion_of_mem hsS
    · push Not at h
      left
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [Set.mem_sUnion] at hx
      obtain ⟨s, hsS, hxs⟩ := hx
      rw [h s hsS] at hxs
      exact hxs

/-- The **cocountable topology**: a set is open iff it is empty or has countable complement. -/
@[instance_reducible]
def cocountableTopology (X : Type*) : TopologicalSpace X where
  IsOpen U := U = ∅ ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · left; simp
    · rcases ht with rfl | ht
      · left; simp
      · right
        rw [Set.compl_inter]
        exact hs.union ht
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hne⟩ := h
      right
      have hscount : sᶜ.Countable := (hS s hsS).resolve_left hne
      apply hscount.mono
      rw [Set.compl_subset_compl]
      exact subset_sUnion_of_mem hsS
    · push Not at h
      left
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      rw [Set.mem_sUnion] at hx
      obtain ⟨s, hsS, hxs⟩ := hx
      rw [h s hsS] at hxs
      exact hxs

/-- The topology in which every point other than `p` is isolated and the open
neighborhoods of `p` are the cofinite sets containing `p`.
This is the one-point compactification of a discrete space (a *Fort space*):
a set is open iff it omits `p` or has finite complement. -/
@[instance_reducible]
def fortTopology {X : Type*} (p : X) : TopologicalSpace X where
  IsOpen U := p ∉ U ∨ Uᶜ.Finite
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with hs | hs
    · left; exact fun h => hs h.1
    · rcases ht with ht | ht
      · left; exact fun h => ht h.2
      · right; rw [Set.compl_inter]; exact hs.union ht
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, p ∈ s ∧ sᶜ.Finite
    · obtain ⟨s, hsS, hps, hsfin⟩ := h
      right
      apply hsfin.subset
      rw [Set.compl_subset_compl]
      exact subset_sUnion_of_mem hsS
    · left
      rw [Set.mem_sUnion]
      push Not
      intro s hsS
      rcases hS s hsS with hps | hsfin
      · exact hps
      · exact fun hps => h ⟨s, hsS, hps, hsfin⟩

/-- The topology in which every point other than `p` is isolated and the open
neighborhoods of `p` are the cocountable sets containing `p`.
This is the one-point Lindelöfication of a discrete space (a *Fortissimo space*):
a set is open iff it omits `p` or has countable complement. -/
@[instance_reducible]
def fortissimoTopology {X : Type*} (p : X) : TopologicalSpace X where
  IsOpen U := p ∉ U ∨ Uᶜ.Countable
  isOpen_univ := Or.inr (by simp)
  isOpen_inter s t hs ht := by
    rcases hs with hs | hs
    · left; exact fun h => hs h.1
    · rcases ht with ht | ht
      · left; exact fun h => ht h.2
      · right; rw [Set.compl_inter]; exact hs.union ht
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, p ∈ s ∧ sᶜ.Countable
    · obtain ⟨s, hsS, hps, hscount⟩ := h
      right
      apply hscount.mono
      rw [Set.compl_subset_compl]
      exact subset_sUnion_of_mem hsS
    · left
      rw [Set.mem_sUnion]
      push Not
      intro s hsS
      rcases hS s hsS with hps | hscount
      · exact hps
      · exact fun hps => h ⟨s, hsS, hps, hscount⟩

end PiBase
