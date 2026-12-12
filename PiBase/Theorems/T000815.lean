module

public import Mathlib
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.TorontoSpace

/-!
# T000815: Toronto ∧ ¬Finite ⇒ ¬Has a cut point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Toronto ∧ ¬Finite ⇒ ¬Has a cut point -/
@[pibase topology T000815]
theorem not_hasCutPoint_of_torontoSpace_of_not_finite (X : Type*) [TopologicalSpace X]
    [TorontoSpace X] (h : ¬Finite X) :
    ¬HasCutPoint X := by
  intro hc
  obtain ⟨p, hp⟩ := hc.exists_cutPoint
  have := not_finite_iff_infinite.1 h
  obtain ⟨e⟩ := TorontoSpace.nonempty_homeomorph ({p}ᶜ : Set X)
    (by simpa using Cardinal.mk_compl_finset_of_infinite (α := X) {p})
  exact hp (isPreconnected_iff_preconnectedSpace.2 
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous))

end PiBase
