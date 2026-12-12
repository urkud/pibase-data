module

public import Mathlib
public import PiBase.Properties.CountablyManySelfMaps

/-!
# T000297: Countably-many continuous self-maps ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countably-many continuous self-maps ⇒ Countable -/
@[pibase topology T000297]
theorem countable_of_countablyManySelfMaps (X : Type*) [TopologicalSpace X]
    [CountablyManySelfMaps X] :
    Countable X := by
  have := (CountablyManySelfMaps.countable (X := X))
  exact Function.Injective.countable (f := fun x : X ↦ ContinuousMap.const X x)
    fun x y h ↦ by simpa using congrArg (fun f : C(X, X) ↦ f x) h


end PiBase
