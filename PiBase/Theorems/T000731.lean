module

public import Mathlib
public import PiBase.Properties.SubparacompactSpace

/-!
# T000731: Countable ∧ $R_0$ ⇒ Subparacompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Countable ∧ $R_0$ ⇒ Subparacompact -/
@[pibase topology T000731]
theorem subparacompactSpace_of_countable_of_r0Space (X : Type*) [TopologicalSpace X] [Countable X]
    [R0Space X] :
    SubparacompactSpace X := by
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  obtain ⟨f, hf⟩ := exists_injective_nat X
  refine ⟨{V | ∃ x : X, V = closure {x}}, ?_, ?_, ?_, ?_⟩
  · refine eq_univ_of_forall fun x => ⟨closure {x}, ⟨x, rfl⟩, subset_closure rfl⟩
  · rintro _ ⟨x, rfl⟩; exact isClosed_closure
  · rintro _ ⟨x, rfl⟩
    have : x ∈ ⋃₀ 𝒰 := by rw [h𝒰.2]; trivial
    obtain ⟨U, hU, hxU⟩ := this
    refine ⟨U, hU, fun y hy => ?_⟩
    have hxy : y ⤳ x := (specializes_iff_mem_closure.2 hy).symm
    exact hxy.mem_open (h𝒰.1 U hU) hxU
  · refine ⟨fun n => {V | ∃ x : X, f x = n ∧ V = closure {x}}, ?_, fun n => ?_⟩
    · ext V; simp
    · intro x
      refine ⟨univ, univ_mem, ?_⟩
      rintro ⟨_, y, hy, rfl⟩ _ ⟨_, z, hz, rfl⟩ _
      have : y = z := hf (hy.trans hz.symm)
      subst this; rfl

end PiBase
