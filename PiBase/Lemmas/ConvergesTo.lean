module

public import Mathlib
public import PiBase.Properties.Common

/-!
# Sets converging to a point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A set converging to `x` yields an injective sequence converging to `x`. -/
theorem ConvergesTo.exists_injective_tendsto {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (h : ConvergesTo S x) : ∃ u : ℕ → X, Function.Injective u ∧ Tendsto u atTop (𝓝 x) := by
  obtain ⟨hS, -, hU⟩ := h
  refine ⟨fun n => (hS.natEmbedding S n : X), ?_, ?_⟩
  · intro a b hab
    exact (hS.natEmbedding S).injective (Subtype.ext hab)
  · intro U hUx
    rw [← Nat.cofinite_eq_atTop]
    have hinj : Function.Injective fun n => (hS.natEmbedding S n : X) := fun a b hab =>
      (hS.natEmbedding S).injective (Subtype.ext hab)
    refine Filter.mem_cofinite.2 ?_
    refine ((hU U hUx).preimage hinj.injOn).subset ?_
    intro n hn
    exact ⟨(hS.natEmbedding S n).2, hn⟩

end PiBase
