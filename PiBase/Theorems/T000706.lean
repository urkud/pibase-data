module

public import Mathlib
public import PiBase.Properties.LocallyArcConnectedSpace
public import PiBase.Theorems.T000705

/-!
# T000706: Locally arc connected ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally arc connected ⇒ $T_1$ -/
@[pibase topology T000706]
theorem t1Space_of_locallyArcConnectedSpace (X : Type*) [TopologicalSpace X]
    [LocallyArcConnectedSpace X] :
    T1Space X := by
  rw [t1Space_iff_exists_open]
  intro x y hxy
  obtain ⟨U, ⟨hUo, hUa⟩, hxU, -⟩ :=
    (LocallyArcConnectedSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  by_cases hyU : y ∈ U
  · have : T1Space U := t1Space_of_arcConnectedSpace U
    have hne : (⟨x, hxU⟩ : U) ≠ ⟨y, hyU⟩ := by simpa [Subtype.ext_iff] using hxy
    obtain ⟨V, hV, hxV, hyV⟩ := t1Space_iff_exists_open.1 this hne
    exact ⟨_, hUo.isOpenMap_subtypeVal V hV, ⟨_, hxV, rfl⟩, by simpa using fun _ => hyV⟩
  · exact ⟨U, hUo, hxU, hyU⟩

end PiBase
