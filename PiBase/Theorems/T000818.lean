module

public import Mathlib
public import PiBase.Properties.TorontoSpace

/-!
# T000818: Finite ⇒ Toronto
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Finite ⇒ Toronto

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T818/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000818]
theorem torontoSpace_of_finite (X : Type*) [TopologicalSpace X] [Finite X] :
    TorontoSpace X := by
  refine ⟨fun Y hY => ?_⟩
  have hc : Y.ncard = Nat.card X := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (Cardinal.eq.mp hY).some
  rw [(Set.eq_univ_iff_ncard Y).mpr hc]
  exact ⟨Homeomorph.Set.univ X⟩

end PiBase
