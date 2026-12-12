module

public import Mathlib
public import PiBase.Properties.EmbeddableInReal

/-!
# T000611: Embeddable in $\mathbb R$ ∧ Connected ∧ ¬Empty ⇒ Contractible
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Embeddable in $\mathbb R$ ∧ Connected ∧ ¬Empty ⇒ Contractible -/
@[pibase topology T000611]
theorem contractibleSpace_of_embeddableInReal_of_preconnectedSpace_of_not_isEmpty (X : Type*)
    [TopologicalSpace X] [EmbeddableInReal X] [PreconnectedSpace X] (h : ¬IsEmpty X) :
    ContractibleSpace X := by
  obtain ⟨f, hf⟩ := EmbeddableInReal.exists_embedding (X := X)
  have hne : (range f).Nonempty := by
    obtain ⟨x⟩ := not_isEmpty_iff.1 h
    exact ⟨f x, x, rfl⟩
  have hconn : IsPreconnected (range f) := isPreconnected_range hf.continuous
  have hconv : Convex ℝ (range f) :=
    (convex_iff_ordConnected).2 (isPreconnected_iff_ordConnected.1 hconn)
  have : ContractibleSpace (range f) := hconv.contractibleSpace hne
  exact hf.toHomeomorph.contractibleSpace

end PiBase
