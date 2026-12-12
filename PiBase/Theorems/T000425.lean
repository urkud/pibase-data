module

public import Mathlib
public import PiBase.Properties.K2HausdorffSpace
public import PiBase.Properties.USSpace

/-!
# T000425: $k_2$-Hausdorff ⇒ US
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_2$-Hausdorff ⇒ US -/
@[pibase topology T000425]
theorem usSpace_of_k2HausdorffSpace (X : Type*) [TopologicalSpace X] [K2HausdorffSpace X] :
    USSpace X := by
  refine ⟨fun u x y hx hy ↦ ?_⟩
  let f : OnePoint ℕ → X := fun k ↦ k.elim x u
  let g : OnePoint ℕ → X := fun k ↦ k.elim y u
  have hf : Continuous f := (OnePoint.continuous_iff_from_nat f).2 hx
  have hg : Continuous g := (OnePoint.continuous_iff_from_nat g).2 hy
  have hc := K2HausdorffSpace.isClosed_eqLocus (ULift.{_, 0} (OnePoint ℕ))
    ⟨f ∘ ULift.down, hf.comp continuous_uliftDown⟩
    ⟨g ∘ ULift.down, hg.comp continuous_uliftDown⟩
  have hc' : IsClosed {k : OnePoint ℕ | f k = g k} := hc.preimage continuous_uliftUp
  have hsub : range ((↑) : ℕ → OnePoint ℕ) ⊆ {k | f k = g k} := by
    rintro _ ⟨n, rfl⟩
    rfl
  exact hc'.closure_subset_iff.2 hsub
    ((OnePoint.denseRange_coe (X := ℕ)).closure_eq ▸ mem_univ OnePoint.infty)

end PiBase
