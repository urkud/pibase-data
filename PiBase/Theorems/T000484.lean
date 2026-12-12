module

public import Mathlib
public import PiBase.Properties.SigmaConnectedSpace

/-!
# T000484: $\sigma$-connected ⇒ Connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $\sigma$-connected ⇒ Connected -/
@[pibase topology T000484]
theorem preconnectedSpace_of_sigmaConnectedSpace (X : Type*) [TopologicalSpace X]
    [SigmaConnectedSpace X] :
    PreconnectedSpace X := by
  refine preconnectedSpace_iff_clopen.2 fun U hU ↦ ?_
  let F : ℕ → Set X := fun n ↦ if n = 0 then U else if n = 1 then Uᶜ else ∅
  have h := SigmaConnectedSpace.subsingleton F (fun n ↦ ?_) ?_ ?_
  · by_contra! hne
    obtain ⟨x, hx⟩ := hne.1
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 hne.2
    have := h (show (F 0).Nonempty from ⟨x, by simpa [F] using hx⟩)
      (show (F 1).Nonempty from ⟨y, by simpa [F] using hy⟩)
    simp at this
  · simp only [F]; split_ifs
    exacts [hU.1, hU.2.isClosed_compl, isClosed_empty]
  · intro i j hij
    simp only [F]; split_ifs <;> simp_all [disjoint_compl_right, disjoint_compl_left]
  · ext x; by_cases hx : x ∈ U
    · simpa using ⟨0, by simpa [F] using hx⟩
    · simpa using ⟨1, by simpa [F] using hx⟩

end PiBase
