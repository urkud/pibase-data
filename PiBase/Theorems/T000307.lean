module

public import Mathlib
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.ScatteredSpace

/-!
# T000307: Locally finite ∧ $T_0$ ⇒ Scattered
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally finite ∧ $T_0$ ⇒ Scattered -/
@[pibase topology T000307]
theorem scatteredSpace_of_locallyFiniteSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [LocallyFiniteSpace X] [T0Space X] :
    ScatteredSpace X := by
  constructor
  intro S ⟨x, hxS⟩
  have key : ∀ n : ℕ, ∀ V : Set X, IsOpen V → (V ∩ S).Finite → (V ∩ S).Nonempty →
      (V ∩ S).ncard = n → ∃ x ∈ S, ∃ U, IsOpen U ∧ U ∩ S = {x} := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hV hfin hne hn
      by_cases hsub : (V ∩ S).Subsingleton
      · obtain ⟨y, hy⟩ := hne
        exact ⟨y, hy.2, V, hV, hsub.eq_singleton_of_mem hy⟩
      · obtain ⟨y, hy, z, hz, hyz⟩ := not_subsingleton_iff.1 hsub
        have : ∃ a ∈ V ∩ S, ∃ b ∈ V ∩ S, ∃ O, IsOpen O ∧ a ∈ O ∧ b ∉ O := by
          obtain ⟨O, hO, hxor⟩ := exists_isOpen_xor_mem hyz
          rcases hxor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨y, hy, z, hz, O, hO, h1, h2⟩
          · exact ⟨z, hz, y, hy, O, hO, h1, h2⟩
        obtain ⟨a, ha, b, hb, O, hO, haO, hbO⟩ := this
        have hss : (V ∩ O) ∩ S ⊂ V ∩ S := by
          refine ⟨fun w hw ↦ ⟨hw.1.1, hw.2⟩, fun h ↦ hbO (h hb).1.2⟩
        exact ih _ (hn ▸ ncard_lt_ncard hss hfin) (V ∩ O) (hV.inter hO)
          (hfin.subset hss.subset) ⟨a, ⟨ha.1, haO⟩, ha.2⟩ rfl
  obtain ⟨U, hU, hUf⟩ := LocallyFiniteSpace.exists_finite x
  exact key _ (interior U) isOpen_interior ((hUf.subset interior_subset).inter_of_left S)
    ⟨x, mem_interior_iff_mem_nhds.2 hU, hxS⟩ rfl

end PiBase
