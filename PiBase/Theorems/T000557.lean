module

public import Mathlib

/-!
# T000557: $T_0$ ∧ Alexandrov ∧ Second countable ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_0$ ∧ Alexandrov ∧ Second countable ⇒ Countable -/
@[pibase topology T000557]
theorem countable_of_t0Space_of_alexandrovDiscrete_of_secondCountableTopology (X : Type*)
    [TopologicalSpace X] [T0Space X] [AlexandrovDiscrete X] [SecondCountableTopology X] :
    Countable X := by
  have hb := isBasis_countableBasis X
  have h1 : ∀ x : X, ∃ B ∈ countableBasis X, B = nhdsKer {x} := fun x => by
    obtain ⟨B, hB, hxB, hBs⟩ := hb.exists_subset_of_mem_open (subset_nhdsKer rfl : x ∈ nhdsKer {x})
      isOpen_nhdsKer
    refine ⟨B, hB, subset_antisymm hBs ?_⟩
    rw [nhdsKer_singleton_subset_iff_mem_nhds]
    exact (hb.isOpen hB).mem_nhds hxB
  choose f hf hfe using h1
  have hinj : Function.Injective f := fun x y hxy => by
    have : nhdsKer {x} = nhdsKer {y} := by rw [← hfe, ← hfe, hxy]
    have h2 : 𝓝 x = 𝓝 y := by
      rw [← principal_nhdsKer_singleton, ← principal_nhdsKer_singleton, this]
    exact (show Inseparable x y from h2).eq
  have := (countable_countableBasis X).to_subtype
  exact
    Function.Injective.countable (f := fun x => (⟨f x, hf x⟩ : countableBasis X))
      (fun x y h => hinj (congrArg Subtype.val h))

end PiBase
