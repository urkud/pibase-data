module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace

/-!
# T000683: Almost discrete ∧ Sequential ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ Sequential ⇒ Fréchet Urysohn -/
@[pibase topology T000683]
theorem frechetUrysohnSpace_of_almostDiscreteSpace_of_sequentialSpace (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] [SequentialSpace X] :
    FrechetUrysohnSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun s x hx ↦ ?_⟩
  by_cases hxs : x ∈ s
  · exact subset_seqClosure hxs
  by_cases hxp : x = p
  · subst hxp
    by_contra hcon
    apply hxs
    have : IsClosed s := by
      apply SequentialSpace.isClosed_of_seq
      intro u y hus hu
      by_cases hy : y = x
      · subst hy
        exact absurd ⟨u, hus, hu⟩ hcon
      · have := hu.eventually (hiso y hy |>.mem_nhds rfl)
        obtain ⟨n, hn⟩ := this.exists
        have : u n = y := hn
        exact this ▸ hus n
    exact absurd (this.closure_eq ▸ hx) hxs
  · exfalso
    have := mem_closure_iff.1 hx _ (hiso x hxp) rfl
    obtain ⟨y, hy, hys⟩ := this
    exact hxs (by rwa [mem_singleton_iff.1 hy] at hys)

end PiBase
