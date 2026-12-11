module

public import Mathlib

/-!
# T000097: Extremally disconnected ∧ Connected ⇒ Hyperconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Extremally disconnected ∧ Connected ⇒ Hyperconnected -/
@[pibase topology T000097]
theorem preirreducibleSpace_of_extremallyDisconnected_of_preconnectedSpace (X : Type*)
    [TopologicalSpace X] [ExtremallyDisconnected X] [PreconnectedSpace X] :
    PreirreducibleSpace X := by
  refine ⟨fun U V hU hV hUn hVn ↦ ?_⟩
  have hcl : IsClopen (closure U) := ⟨isClosed_closure, ExtremallyDisconnected.open_closure U hU⟩
  have hU' : closure U = univ := (isClopen_iff.1 hcl).resolve_left fun h ↦ by
    simpa [h] using (hUn.mono inter_subset_right).mono subset_closure
  obtain ⟨x, -, hx⟩ := hVn
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 (hU' ▸ mem_univ x) V hV hx
  exact ⟨y, trivial, hyU, hyV⟩


end PiBase
