module

public import Mathlib
public import PiBase.Properties.ScatteredSpace
public import PiBase.Properties.SoberSpace

/-!
# T000865: Scattered ⇒ Sober
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Scattered ⇒ Sober

Proof ported from [pibase-lean](https://github.com/felixpernegger/pibase-lean/blob/1e10da4c0460ff954a2ba828427df082bda8c461/PiBaseLean/Theorems/T865/Theorem.lean)
by Felix Pernegger and contributors (Apache-2.0). -/
@[pibase topology T000865]
theorem soberSpace_of_scatteredSpace (X : Type*) [TopologicalSpace X] [ScatteredSpace X] :
    SoberSpace X := by
  have key : ∀ S : Set X, IsIrreducible S → IsClosed S → ∃ p, IsGenericPoint p S := by
    intro S hSi hSc
    obtain ⟨p, pS, U, hUo, hU⟩ := ScatteredSpace.exists_isolated S hSi.nonempty
    have pU : p ∈ U := by
      have : p ∈ U ∩ S := by rw [hU]; rfl
      exact this.1
    refine ⟨p, ?_⟩
    apply subset_antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr pS) hSc
    · intro y yS
      by_contra hy
      obtain ⟨z, zS, zU, zV⟩ := hSi.2 U (closure {p})ᶜ hUo isClosed_closure.isOpen_compl
        ⟨p, pS, pU⟩ ⟨y, yS, hy⟩
      have : z ∈ U ∩ S := ⟨zU, zS⟩
      rw [hU] at this
      exact zV (subset_closure this)
  have : QuasiSober X := ⟨fun hS hc => key _ hS hc⟩
  have : T0Space X := by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨z, hz, U, hUo, hU⟩ := ScatteredSpace.exists_isolated {x, y} ⟨x, by simp⟩
    have hiff : x ∈ U ↔ y ∈ U := hxy.mem_open_iff hUo
    have hmem : ∀ w, w ∈ ({x, y} : Set X) → w ∈ U → w = z := by
      intro w hw hwU
      have : w ∈ U ∩ {x, y} := ⟨hwU, hw⟩
      rw [hU] at this
      exact this
    have hzU : z ∈ U := by
      have : z ∈ U ∩ {x, y} := by rw [hU]; rfl
      exact this.1
    rcases hz with rfl | rfl
    · exact (hmem y (by simp) (hiff.mp hzU)).symm
    · exact hmem x (by simp) (hiff.mpr hzU)
  exact {}

end PiBase
