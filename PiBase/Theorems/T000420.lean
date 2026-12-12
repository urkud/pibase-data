module

public import Mathlib
public import PiBase.Properties.SemiHausdorffSpace

/-!
# T000420: $T_2$ ⇒ Semi-Hausdorff
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_2$ ⇒ Semi-Hausdorff -/
@[pibase topology T000420]
theorem semiHausdorffSpace_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] :
    SemiHausdorffSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  refine ⟨interior (closure U), isOpen_interior, ?_,
    hU.subset_interior_iff.2 subset_closure hxU, ?_⟩
  · exact interior_closure_idem
  · intro hy
    obtain ⟨z, hz⟩ := mem_closure_iff.1 (interior_subset hy) V hV hyV
    exact hUV.ne_of_mem hz.2 hz.1 rfl

end PiBase
