module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.SemiregularSpace

/-!
# Almost discrete spaces that are not semiregular
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X]

/-- An almost discrete space that is not semiregular is a Sierpiński space `{x, p}` (with `x`
isolated and `{x, p}` open) together with a discrete space. -/
theorem exists_of_almostDiscreteSpace_of_not_semiregularSpace [AlmostDiscreteSpace X]
    (h : ¬SemiregularSpace X) :
    ∃ p x : X, x ≠ p ∧ (∀ y, y ≠ p → IsOpen {y}) ∧ IsOpen ({x, p} : Set X) ∧
      p ∈ closure {x} := by
  obtain ⟨p, -, hp⟩ := AlmostDiscreteSpace.exists_point (X := X)
  by_contra hcon
  push Not at hcon
  refine h ⟨{U | IsOpen U ∧ interior (closure U) = U}, ?_, fun O hO ↦ hO.2⟩
  refine isTopologicalBasis_of_isOpen_of_nhds (fun u hu ↦ hu.1) fun a u ha hu ↦ ?_
  by_cases hap : a = p
  · subst hap
    refine ⟨u, ⟨hu, ?_⟩, ha, subset_rfl⟩
    have : closure u = u := by
      refine subset_antisymm (fun y hy ↦ ?_) subset_closure
      by_cases hyp : y = a
      · exact hyp ▸ ha
      · obtain ⟨z, hz, hzu⟩ := mem_closure_iff.1 hy {y} (hp y hyp) rfl
        exact (mem_singleton_iff.1 hz) ▸ hzu |> fun h ↦ by simpa using h
    rw [this, hu.interior_eq]
  · refine ⟨{a}, ⟨hp a hap, ?_⟩, rfl, singleton_subset_iff.2 ha⟩
    refine subset_antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure (hp a hap))
    by_contra hza
    have hzcl : z ∈ closure {a} := interior_subset hz
    have hzp : z = p := by
      by_contra hzp
      obtain ⟨w, hw, hwa⟩ := mem_closure_iff.1 hzcl {z} (hp z hzp) rfl
      exact hza (by simpa [mem_singleton_iff.1 hw] using hwa)
    subst hzp
    refine hcon z a hap hp ?_ hzcl
    have hW : IsOpen (interior (closure {a})) := isOpen_interior
    have hsub : interior (closure {a}) = {a, z} := by
      refine subset_antisymm (fun y hy ↦ ?_) ?_
      · by_cases hyp : y = z
        · exact Or.inr hyp
        · left
          by_contra hya
          obtain ⟨w, hw, hwa⟩ := mem_closure_iff.1 (interior_subset hy) {y} (hp y hyp) rfl
          exact hya (by simpa [mem_singleton_iff.1 hw] using hwa)
      · rintro y (rfl | rfl)
        · obtain ⟨w, hw, hwa⟩ := mem_closure_iff.1 hzcl _ hW hz
          exact (mem_singleton_iff.1 hwa) ▸ hw
        · exact hz
    rwa [← hsub]

end PiBase
