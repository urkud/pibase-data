module

public import Mathlib
public import PiBase.Properties.CountableChainCondition
public import PiBase.Properties.HasCountableSpread

/-!
# T000563: Has countable spread ⇒ Countable chain condition
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable spread ⇒ Countable chain condition -/
@[pibase topology T000563]
theorem countableChainCondition_of_hasCountableSpread (X : Type*) [TopologicalSpace X]
    [HasCountableSpread X] :
    CountableChainCondition X := by
  refine ⟨fun 𝒰 h hd => ?_⟩
  have h1 : ∀ U ∈ 𝒰, ∃ x, x ∈ U := fun U hU => (h U hU).2
  rcases 𝒰.eq_empty_or_nonempty with rfl | ⟨U0, hU0⟩
  · exact countable_empty
  have : Nonempty X := ⟨(h1 U0 hU0).choose⟩
  choose! f hfU using h1
  have hinj : InjOn f 𝒰 := fun U hU V hV hUV => by
    by_contra hne
    have := hd hU hV hne
    exact (Set.disjoint_left.1 this) (hfU U hU) (hUV ▸ hfU V hV)
  have hdisc : DiscreteTopology (f '' 𝒰) := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨x, U, hU, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨U, (h U hU).1, ?_⟩
    ext ⟨y, V, hV, rfl⟩
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hne
      have hUV : U ≠ V := fun e => hne (by subst e; rfl)
      exact (Set.disjoint_left.1 (hd hU hV hUV)) hy (hfU V hV)
    · intro e; have e2 : f V = f U := congrArg Subtype.val e
      rw [e2]; exact hfU U hU
  have := HasCountableSpread.countable (f '' 𝒰) hdisc
  exact (mapsTo_image f 𝒰).countable_of_injOn hinj this

end PiBase
