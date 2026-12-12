module

public import Mathlib
public import PiBase.Properties.ArcConnectedSpace

/-!
# T000705: Arc connected ⇒ $T_1$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Arc connected ⇒ $T_1$ -/
@[pibase topology T000705]
theorem t1Space_of_arcConnectedSpace (X : Type*) [TopologicalSpace X] [ArcConnectedSpace X] :
    T1Space X := by
  rw [t1Space_iff_exists_open]
  intro x y hxy
  obtain ⟨γ, hγ⟩ := ArcConnectedSpace.exists_arc x y hxy
  obtain ⟨U, hU, hpre⟩ := hγ.isInducing.isOpen_iff.1
    (show IsOpen (Set.Iio (⟨1/2, by norm_num, by norm_num⟩ : unitInterval)) from isOpen_Iio)
  refine ⟨U, hU, ?_, ?_⟩
  · have : (0 : unitInterval) ∈ γ ⁻¹' U := by
      rw [hpre]; show (0 : unitInterval) < ⟨1/2, by norm_num, by norm_num⟩
      exact_mod_cast (by norm_num : (0:ℝ) < 1/2)
    simpa using this
  · intro h
    have : (1 : unitInterval) ∈ γ ⁻¹' U := by simpa using h
    rw [hpre] at this
    have : (1:ℝ) < 1/2 := this
    norm_num at this

end PiBase
