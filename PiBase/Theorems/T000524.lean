module

public import Mathlib
public import PiBase.Properties.CardinalityLtContinuum
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000524: Completely metrizable ∧ ¬Has an isolated point ∧ ¬Empty ⇒ ¬Cardinality $\lt\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Completely metrizable ∧ ¬Has an isolated point ∧ ¬Empty ⇒ ¬Cardinality $\lt\mathfrak c$ -/
@[pibase topology T000524]
theorem not_cardinalityLtContinuum_of_isCompletelyMetrizableSpace_of_not_hasIsolatedPoint_of_not_isEmpty
    (X : Type*) [TopologicalSpace X] [TopologicalSpace.IsCompletelyMetrizableSpace X]
    (h : ¬HasIsolatedPoint X) (h1 : ¬IsEmpty X) :
    ¬CardinalityLtContinuum X := by
  rintro ⟨hlt⟩
  let := upgradeIsCompletelyMetrizable X
  have : PerfectSpace X := perfectSpace_iff_forall_not_isolated.2 fun x ↦
    ⟨fun hx ↦ h ⟨x, (isOpen_singleton_iff_punctured_nhds x).2 hx⟩⟩
  obtain ⟨x⟩ := not_isEmpty_iff.1 h1
  obtain ⟨f, -, -, hf⟩ :=
    (PerfectSpace.univ_perfect (α := X)).exists_nat_bool_injection ⟨x, mem_univ x⟩
  have := Cardinal.lift_mk_le_lift_mk_of_injective hf
  simp at this
  exact hlt.not_ge this

end PiBase
