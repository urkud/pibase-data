module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.CardinalityGeThree
public import PiBase.Spaces.Sierpinski

/-!
# Traits of `Sierpinski` (S000010)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.Sierpinski

/-- Open sets of `Sierpinski`: a set is open iff it is empty or contains `0`. -/
theorem isOpen_iff {s : Set Sierpinski} :
    IsOpen s ↔ s = ∅ ∨ WithTopology.toTopology _ 0 ∈ s := by
  rw [WithTopology.isOpen_iff]
  change _ = ∅ ∨ 0 ∈ _ ↔ _
  rw [← preimage_empty, (WithTopology.toTopology_surjective _).preimage_injective.eq_iff]
  rfl

/-- S000010 has P000125. -/
@[pibase_trait]
theorem nontrivial : Nontrivial Sierpinski :=
  inferInstance

/-- S000010 has P000175 false. -/
@[pibase_trait]
theorem not_cardinalityGeThree : ¬CardinalityGeThree Sierpinski := by
  rintro ⟨h⟩
  rw [mk_congr (WithTopology.equiv (Fin 2) _)] at h
  simp at h
  norm_num at h

/-- S000010 has P000196. -/
@[pibase_trait]
theorem hereditarilyConnectedSpace : HereditarilyConnectedSpace Sierpinski where
  isPreconnected S := by
    by_cases h0 : WithTopology.toTopology _ 0 ∈ S
    · refine IsPreirreducible.isPreconnected fun u v hu hv ⟨x, hxS, hxu⟩ ⟨y, hyS, hyv⟩ ↦ ?_
      rcases isOpen_iff.1 hu with rfl | hu
      · simp at hxu
      rcases isOpen_iff.1 hv with rfl | hv
      · simp at hyv
      exact ⟨_, h0, hu, hv⟩
    · refine Subsingleton.isPreconnected fun x hx y hy ↦ ?_
      obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective _ x
      obtain ⟨j, rfl⟩ := WithTopology.toTopology_surjective _ y
      fin_cases i <;> fin_cases j <;> simp_all

/-- S000010 has P000201. -/
@[pibase_trait]
theorem hasGenericPoint : HasGenericPoint Sierpinski := by
  refine ⟨WithTopology.toTopology _ 0, isGenericPoint_iff_specializes.2 fun y ↦
    iff_of_true ?_ trivial⟩
  rw [specializes_iff_forall_open]
  intro s hs hy
  rcases isOpen_iff.1 hs with rfl | h
  · simp at hy
  · exact h

/-- S000010 has P000203. -/
@[pibase_trait]
theorem almostDiscreteSpace : AlmostDiscreteSpace Sierpinski := by
  refine ⟨WithTopology.toTopology _ 1, ?_, fun x hx ↦ ?_⟩
  · rw [isOpen_iff]
    simp only [(singleton_nonempty _).ne_empty, mem_singleton_iff, false_or]
    exact fun h ↦ absurd (WithTopology.toTopology_injective _ h) (by decide)
  · obtain ⟨i, rfl⟩ := WithTopology.toTopology_surjective _ x
    fin_cases i
    · exact isOpen_iff.2 (.inr rfl)
    · exact absurd rfl hx

end PiBase.Sierpinski
