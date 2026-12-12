module

public import Mathlib
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.HasGDeltaDiagonal

/-!
# T000719: Developable ∧ $T_0$ ⇒ Has a $G_\delta$-diagonal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Developable ∧ $T_0$ ⇒ Has a $G_\delta$-diagonal -/
@[pibase topology T000719]
theorem hasGDeltaDiagonal_of_developableSpace_of_t0Space (X : Type*) [TopologicalSpace X]
    [DevelopableSpace X] [T0Space X] :
    HasGDeltaDiagonal X := by
  obtain ⟨𝒰, hcov, hbasis⟩ := DevelopableSpace.exists_development (X := X)
  refine ⟨?_⟩
  have key : diagonal X = ⋂ n, ⋃ U ∈ 𝒰 n, U ×ˢ U := by
    ext ⟨x, y⟩
    simp only [mem_diagonal_iff, mem_iInter, mem_iUnion, mem_prod, exists_prop]
    constructor
    · rintro rfl n
      obtain ⟨U, hU, hxU⟩ := (show x ∈ ⋃₀ 𝒰 n by rw [(hcov n).2]; exact mem_univ _)
      exact ⟨U, hU, hxU, hxU⟩
    · intro h
      have h2 : ∀ s ∈ 𝓝 y, x ∈ s := by
        intro s hs
        obtain ⟨n, -, hn⟩ := (hbasis y).mem_iff.1 hs
        obtain ⟨U, hU, hxU, hyU⟩ := h n
        exact hn ⟨U, ⟨hU, hyU⟩, hxU⟩
      have h3 : ∀ s ∈ 𝓝 x, y ∈ s := by
        intro s hs
        obtain ⟨n, -, hn⟩ := (hbasis x).mem_iff.1 hs
        obtain ⟨U, hU, hxU, hyU⟩ := h n
        exact hn ⟨U, ⟨hU, hxU⟩, hyU⟩
      refine (Inseparable.eq (?_ : Inseparable x y))
      rw [inseparable_iff_specializes_and]
      constructor
      · rw [specializes_iff_forall_open]; intro s hs hys; exact h2 s (hs.mem_nhds hys)
      · rw [specializes_iff_forall_open]; intro s hs hxs; exact h3 s (hs.mem_nhds hxs)
  rw [key]
  refine IsGδ.iInter_of_isOpen fun n => ?_
  exact isOpen_biUnion fun U hU => ((hcov n).1 U hU).prod ((hcov n).1 U hU)

end PiBase
