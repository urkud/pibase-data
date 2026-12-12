module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.HasCoarserSeparableMetrizableTopology

/-!
# T000412: Has a coarser separable metrizable topology ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

open Cardinal

/-- Has a coarser separable metrizable topology ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000412]
theorem cardinalityLeContinuum_of_hasCoarserSeparableMetrizableTopology (X : Type*)
    [TopologicalSpace X] [HasCoarserSeparableMetrizableTopology X] :
    CardinalityLeContinuum X := by
  rename_i tX _
  obtain ⟨t', -, hs, hm⟩ := HasCoarserSeparableMetrizableTopology.exists_coarser (X := X)
  have h2 : @SecondCountableTopology X t' := by
    let := @metrizableSpaceMetric X t' hm
    exact @UniformSpace.secondCountable_of_separable X _ _ hs
  have key : #X ≤ 𝔠 := by
    obtain ⟨b, hbc, -, hb⟩ := @exists_countable_basis X t' h2
    let f : X → Set b := fun x ↦ {A | x ∈ (A : Set X)}
    have hf : Function.Injective f := by
      intro x y hxy
      refine (@inseparable_iff_forall_isOpen X t' x y |>.2 fun U hU ↦ ?_).eq
      have key : ∀ a c : X, f a = f c → a ∈ U → c ∈ U := fun a c hac ha ↦ by
        obtain ⟨A, hA, haA, hAU⟩ := hb.exists_subset_of_mem_open ha hU
        have : (⟨A, hA⟩ : b) ∈ f c := hac ▸ haA
        exact hAU this
      exact ⟨key x y hxy, key y x hxy.symm⟩
    calc #X ≤ #(Set b) := Cardinal.mk_le_of_injective hf
      _ = 2 ^ #b := Cardinal.mk_set
      _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero hbc.le_aleph0
      _ = 𝔠 := Cardinal.two_power_aleph0
  exact @CardinalityLeContinuum.mk X tX key

end PiBase
