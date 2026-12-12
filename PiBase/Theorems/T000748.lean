module

public import Mathlib
public import PiBase.Properties.Alpha1Space

/-!
# T000748: First countable ⇒ $\alpha_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ⇒ $\alpha_1$ -/
@[pibase topology T000748]
theorem alpha1Space_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] :
    Alpha1Space X := by
  refine ⟨fun x S hS => ?_⟩
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  have hVn : ∀ n, V n ∈ 𝓝 x := fun n => hV.mem n
  refine ⟨⋃ n, S n ∩ V n, iUnion_mono fun n => inter_subset_left, ⟨?_, ?_, ?_⟩, fun n => ?_⟩
  · intro hfin
    have h0 : (S 0 ∩ V 0 : Set X) ⊆ ⋃ n, S n ∩ V n := subset_iUnion (fun n => S n ∩ V n) 0
    have : (S 0 : Set X) ⊆ (S 0 \ V 0) ∪ (⋃ n, S n ∩ V n) := by
      intro y hy
      by_cases h : y ∈ V 0
      · exact Or.inr (h0 ⟨hy, h⟩)
      · exact Or.inl ⟨hy, h⟩
    exact (hS 0).1 ((((hS 0).2.2 _ (hVn 0)).union hfin).subset this)
  · exact countable_iUnion fun n => ((hS n).2.1).mono inter_subset_left
  · intro U hU
    obtain ⟨m, hm⟩ := hV.mem_iff.1 hU
    refine (finite_iUnion (ι := Fin m) fun i => (hS i).2.2 U hU).subset ?_
    intro y ⟨hy, hyU⟩
    obtain ⟨n, hyn, hyV⟩ := mem_iUnion.1 hy
    have : n < m := by
      by_contra hnm
      exact hyU (hm ((hV.antitone (not_lt.1 hnm)) hyV))
    exact mem_iUnion.2 ⟨⟨n, this⟩, hyn, hyU⟩
  · refine ((hS n).2.2 _ (hVn n)).subset ?_
    intro y ⟨hy, hyT⟩
    exact ⟨hy, fun h => hyT (mem_iUnion.2 ⟨n, hy, h⟩)⟩

end PiBase
