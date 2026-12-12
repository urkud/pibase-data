module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000565: Locally finite ⇒ Alexandrov
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ⇒ Alexandrov -/
@[pibase topology T000565]
theorem alexandrovDiscrete_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] :
    AlexandrovDiscrete X := by
  refine ⟨fun S hS => ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, hU, hUf⟩ := LocallyFiniteSpace.exists_finite x
  have hfin : ((fun s => s ∩ U) '' S).Finite :=
    (hUf.finite_subsets.subset (by rintro _ ⟨s, -, rfl⟩; exact inter_subset_right))
  have h1 : ⋂₀ ((fun s => s ∩ U) '' S) ∈ 𝓝 x := by
    rw [sInter_mem hfin]
    rintro _ ⟨s, hs, rfl⟩
    exact inter_mem ((hS s hs).mem_nhds (hx s hs)) hU
  refine mem_of_superset h1 ?_
  intro y hy s hs
  exact (hy _ ⟨s, hs, rfl⟩).1

end PiBase
