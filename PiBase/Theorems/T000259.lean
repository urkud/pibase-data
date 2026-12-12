module

public import Mathlib
public import PiBase.Properties.HasCountableNetwork

/-!
# T000259: Countable ⇒ Has a countable network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ⇒ Has a countable network -/
@[pibase topology T000259]
theorem hasCountableNetwork_of_countable (X : Type*) [TopologicalSpace X] [Countable X] :
    HasCountableNetwork X := by
  refine ⟨⟨Set.range fun x : X => {x}, ?_, Set.countable_range _⟩⟩
  intro U _ x hx
  exact ⟨{x}, ⟨x, rfl⟩, rfl, singleton_subset_iff.2 hx⟩

end PiBase
