module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace
public import PiBase.Lemmas.Collectionwise
public import PiBase.Properties.HasCountableExtent

/-!
# T000662: Has countable extent ∧ $T_4$ ⇒ Collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable extent ∧ $T_4$ ⇒ Collectionwise normal -/
@[pibase topology T000662]
theorem collectionwiseNormalSpace_of_hasCountableExtent_of_t4Space (X : Type*)
    [TopologicalSpace X] [HasCountableExtent X] [T4Space X] :
    CollectionwiseNormalSpace X := by
  refine collectionwiseNormalSpace_of_normalSpace_of_countable fun ι F _ hF ↦ ?_
  obtain ⟨g, hg, -, hd, hlf⟩ := exists_injective_discrete_of_isDiscreteFamily F hF
  have hcl : IsClosed (range g) := by
    have := hlf.isClosed_iUnion fun i ↦ isClosed_singleton
    simpa [← range_eq_iUnion] using this
  have hc := HasCountableExtent.countable _ hcl hd
  have : Countable {i // (F i).Nonempty} := by
    have := Set.countable_coe_iff.2 hc
    exact (Function.Injective.codRestrict (s := range g) (fun i ↦ mem_range_self i) hg).countable
  exact Set.countable_coe_iff.1 this

end PiBase
