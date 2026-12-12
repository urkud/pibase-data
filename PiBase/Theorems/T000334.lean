module

public import Mathlib
public import PiBase.Properties.CardinalityLeContinuum
public import PiBase.Properties.HasCountableNetwork

/-!
# T000334: Has a countable network ∧ $T_0$ ⇒ Cardinality $\leq\mathfrak c$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

/-- Has a countable network ∧ $T_0$ ⇒ Cardinality $\leq\mathfrak c$ -/
@[pibase topology T000334]
theorem cardinalityLeContinuum_of_hasCountableNetwork_of_t0Space (X : Type*) [TopologicalSpace X]
    [HasCountableNetwork X] [T0Space X] :
    CardinalityLeContinuum X := by
  obtain ⟨𝒩, h𝒩, hc⟩ := HasCountableNetwork.exists_network (X := X)
  refine ⟨?_⟩
  let f : X → Set 𝒩 := fun x ↦ {A | x ∈ (A : Set X)}
  have hf : Function.Injective f := by
    intro x y hxy
    refine (inseparable_iff_forall_isOpen.2 fun U hU ↦ ?_).eq
    have key : ∀ a b : X, f a = f b → a ∈ U → b ∈ U := fun a b hab ha ↦ by
      obtain ⟨A, hA, haA, hAU⟩ := h𝒩 U hU a ha
      have : (⟨A, hA⟩ : 𝒩) ∈ f b := hab ▸ haA
      exact hAU this
    exact ⟨key x y hxy, key y x hxy.symm⟩
  calc #X ≤ #(Set 𝒩) := Cardinal.mk_le_of_injective hf
    _ = 2 ^ #𝒩 := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left two_ne_zero hc.le_aleph0
    _ = 𝔠 := Cardinal.two_power_aleph0

end PiBase
