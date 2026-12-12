module

public import Mathlib
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork
public import PiBase.Properties.LocallyFiniteSpace

/-!
# T000677: Locally finite ⇒ Has a $\sigma$-locally finite network
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ⇒ Has a $\sigma$-locally finite network -/
@[pibase topology T000677]
theorem hasSigmaLocallyFiniteNetwork_of_locallyFiniteSpace (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] :
    HasSigmaLocallyFiniteNetwork X := by
  refine ⟨⟨range fun x : X ↦ ({x} : Set X), ?_, fun _ ↦ range fun x : X ↦ ({x} : Set X), ?_,
    ?_⟩⟩
  · intro U hU x hx
    exact ⟨{x}, ⟨x, rfl⟩, rfl, singleton_subset_iff.2 hx⟩
  · exact (iUnion_const _).symm
  · intro n x
    obtain ⟨U, hU, hfin⟩ := LocallyFiniteSpace.exists_finite x
    refine ⟨U, hU, (hfin.image fun y : X ↦
      (⟨{y}, y, rfl⟩ : range fun x : X ↦ ({x} : Set X))).subset ?_⟩
    rintro ⟨_, y, rfl⟩ ⟨z, hz, hzU⟩
    obtain rfl : z = y := hz
    exact ⟨z, hzU, rfl⟩

end PiBase
