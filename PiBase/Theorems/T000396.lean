module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace
public import PiBase.Properties.PSpace

/-!
# T000396: P-space ∧ Functionally Hausdorff ⇒ Totally separated
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ∧ Functionally Hausdorff ⇒ Totally separated -/
@[pibase topology T000396]
theorem totallySeparatedSpace_of_pSpace_of_functionallyHausdorffSpace (X : Type*)
    [TopologicalSpace X] [PSpace X] [FunctionallyHausdorffSpace X] :
    TotallySeparatedSpace X := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun a b hab ↦ ?_
  obtain ⟨f, hfa, hfb⟩ := FunctionallyHausdorffSpace.exists_continuousMap a b hab
  have heq : f ⁻¹' {0} = ⋂ n : ℕ, f ⁻¹' {t | (t : ℝ) < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · intro hx n
      rw [hx]
      simp only [Set.Icc.coe_zero]
      positivity
    · intro h
      by_contra hx
      have hpos : (0 : ℝ) < f x :=
        lt_of_le_of_ne (f x).2.1 fun h' ↦ hx (Subtype.ext h'.symm)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact (h n).not_gt hn
  refine ⟨f ⁻¹' {0}, ⟨isClosed_singleton.preimage f.continuous, ?_⟩, hfa, ?_⟩
  · rw [heq]
    exact PSpace.isOpen_iInter _ fun n ↦
      (isOpen_lt continuous_subtypeVal continuous_const).preimage f.continuous
  · simp [hfb]

end PiBase
