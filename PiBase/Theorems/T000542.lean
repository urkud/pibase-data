module

public import Mathlib
public import PiBase.Properties.ShrinkingSpace

/-!
# T000542: Shrinking ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Shrinking ⇒ Normal -/
@[pibase topology T000542]
theorem normalSpace_of_shrinkingSpace (X : Type*) [TopologicalSpace X] [ShrinkingSpace X] :
    NormalSpace X := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  obtain ⟨V, hV, hVcov⟩ := ShrinkingSpace.exists_shrinking (ULift Bool)
    (fun b ↦ if b.down then sᶜ else tᶜ) (fun b ↦ by split_ifs <;> simp [hs, ht]) (by
      refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
      by_cases hx : x ∈ s
      · exact ⟨⟨false⟩, by simpa using fun h ↦ hst.notMem_of_mem_left hx h⟩
      · exact ⟨⟨true⟩, by simpa using hx⟩)
  refine ⟨(closure (V ⟨true⟩))ᶜ, (closure (V ⟨false⟩))ᶜ, isClosed_closure.isOpen_compl,
    isClosed_closure.isOpen_compl, fun x hx h ↦ ?_, fun x hx h ↦ ?_, ?_⟩
  · simpa [hx] using (hV ⟨true⟩).2 h
  · simpa [hx] using (hV ⟨false⟩).2 h
  · refine disjoint_left.2 fun x h1 h2 ↦ ?_
    obtain ⟨⟨b⟩, hb⟩ := mem_iUnion.1 (hVcov ▸ mem_univ x)
    cases b
    · exact h2 (subset_closure hb)
    · exact h1 (subset_closure hb)

end PiBase
