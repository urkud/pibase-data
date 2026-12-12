module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace
public import PiBase.Lemmas.Collectionwise
public import PiBase.Properties.HasCountableSpread

/-!
# T000661: Has countable spread ∧ Normal ⇒ Collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has countable spread ∧ Normal ⇒ Collectionwise normal -/
@[pibase topology T000661]
theorem collectionwiseNormalSpace_of_hasCountableSpread_of_normalSpace (X : Type*)
    [TopologicalSpace X] [HasCountableSpread X] [NormalSpace X] :
    CollectionwiseNormalSpace X := by
  refine collectionwiseNormalSpace_of_normalSpace_of_countable fun ι F _ hF ↦ ?_
  obtain ⟨g, hg, -, hd, -⟩ := exists_injective_discrete_of_isDiscreteFamily F hF
  have hc := HasCountableSpread.countable _ hd
  have : Countable {i // (F i).Nonempty} := by
    have := Set.countable_coe_iff.2 hc
    exact (Function.Injective.codRestrict (s := range g) (fun i ↦ mem_range_self i) hg).countable
  exact Set.countable_coe_iff.1 this

end PiBase
