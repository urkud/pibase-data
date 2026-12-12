module

public import Mathlib
public import PiBase.Properties.KRothbergerSpace
public import PiBase.Properties.StrategicKRothbergerSpace

/-!
# T000366: Strategically $k$-Rothberger ⇒ $k$-Rothberger
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Strategically $k$-Rothberger ⇒ $k$-Rothberger -/
@[pibase topology T000366]
theorem kRothbergerSpace_of_strategicKRothbergerSpace (X : Type*) [TopologicalSpace X]
    [StrategicKRothbergerSpace X] :
    KRothbergerSpace X := by
  obtain ⟨σ, hσ, hw⟩ := StrategicKRothbergerSpace.winning (X := X)
  exact ⟨fun 𝒰 h𝒰 ↦ ⟨fun n ↦ σ n (fun i ↦ 𝒰 i), fun n ↦ hσ n _, hw 𝒰 h𝒰⟩⟩

end PiBase
