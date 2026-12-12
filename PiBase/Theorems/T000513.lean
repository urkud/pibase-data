module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000513: Locally finite ⇒ Quasi-sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A finite space is quasi-sober. -/
lemma quasiSober_of_finite (Y : Type*) [TopologicalSpace Y] [Finite Y] : QuasiSober Y := by
  refine ⟨fun {S} hS hSc ↦ ?_⟩
  have := Fintype.ofFinite Y
  classical
  obtain ⟨z, hz, hSz⟩ := (isIrreducible_iff_sUnion_isClosed.1 hS)
    (S.toFinset.image fun y ↦ closure {y}) (by simp)
    (fun y hy ↦ by simpa using ⟨y, hy, subset_closure rfl⟩)
  simp only [Finset.mem_image, mem_toFinset] at hz
  obtain ⟨y, hyS, rfl⟩ := hz
  exact ⟨y, le_antisymm (hSc.closure_subset_iff.2 (by simpa using hyS)) hSz⟩

/-- Locally finite ⇒ Quasi-sober -/
@[pibase topology T000513]
theorem quasiSober_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X] [LocallyFiniteSpace X] :
    QuasiSober X := by
  have : ∀ s : {V : Set X | IsOpen V ∧ V.Finite}, QuasiSober s := fun s ↦
    have := s.2.2.to_subtype
    quasiSober_of_finite _
  refine quasiSober_of_open_cover {V : Set X | IsOpen V ∧ V.Finite} (fun s ↦ s.2.1) ?_
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨U, hU, hUf⟩ := LocallyFiniteSpace.exists_finite x
  exact ⟨interior U, ⟨isOpen_interior, hUf.subset interior_subset⟩, mem_interior_iff_mem_nhds.2 hU⟩

end PiBase
