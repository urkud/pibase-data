module

public import Mathlib
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Lemmas.Cofinite

/-!
# T000783: Has a cofinite topology ∧ ¬Finite ⇒ Hyperconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ∧ ¬Finite ⇒ Hyperconnected -/
@[pibase topology T000783]
theorem preirreducibleSpace_of_hasCofiniteTopology_of_not_finite (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] (h : ¬Finite X) :
    PreirreducibleSpace X := by
  have : Infinite X := not_finite_iff_infinite.1 h
  refine ⟨fun u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ => ?_⟩
  rw [HasCofiniteTopology.isOpen_iff'] at hu hv
  have hu' : uᶜ.Finite := hu.resolve_left (by rintro rfl; simp at hxu)
  have hv' : vᶜ.Finite := hv.resolve_left (by rintro rfl; simp at hyv)
  obtain ⟨z, hz⟩ := (hu'.union hv').infinite_compl.nonempty
  exact ⟨z, mem_univ _, by simpa using hz⟩

end PiBase
