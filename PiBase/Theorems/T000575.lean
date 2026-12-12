module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.HereditarilyCollectionwiseNormalSpace

/-!
# T000575: Almost discrete ⇒ Hereditarily collectionwise normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ⇒ Hereditarily collectionwise normal -/
@[pibase topology T000575]
theorem hereditarilyCollectionwiseNormalSpace_of_almostDiscreteSpace (X : Type*)
    [TopologicalSpace X] [AlmostDiscreteSpace X] :
    HereditarilyCollectionwiseNormalSpace X := by
  classical
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun S => ⟨fun ι F hFc hFd => ?_⟩⟩
  have hiso' : ∀ x : S, (x : X) ≠ p → IsOpen ({x} : Set S) := fun x hx => by
    have := (hiso x hx).preimage (continuous_subtypeVal (p := (· ∈ S)))
    convert this using 1
    ext y
    simp [Subtype.ext_iff]
  have hopen : ∀ T : Set S, (∀ x ∈ T, (x : X) ≠ p) → IsOpen T := fun T hT => by
    have : T = ⋃ x ∈ T, ({x} : Set S) := (biUnion_of_singleton T).symm
    rw [this]
    exact isOpen_biUnion fun x hx => hiso' x (hT x hx)
  have hdisj : ∀ i j, i ≠ j → Disjoint (F i) (F j) := fun i j hij => by
    rw [Set.disjoint_left]
    intro x hi hj
    obtain ⟨N, hN, hNs⟩ := hFd x
    exact hij (hNs ⟨x, hi, mem_of_mem_nhds hN⟩ ⟨x, hj, mem_of_mem_nhds hN⟩)
  by_cases hq : ∃ q : S, (q : X) = p
  · obtain ⟨q, hqp⟩ := hq
    obtain ⟨N, hN, hNs⟩ := hFd q
    have hN' : IsOpen (interior N) := isOpen_interior
    have hqN : q ∈ interior N := mem_interior_iff_mem_nhds.2 hN
    have hsub : ∀ i j, (F i ∩ interior N).Nonempty → (F j ∩ interior N).Nonempty → i = j :=
      fun i j hi hj => hNs (hi.mono (inter_subset_inter_right _ interior_subset))
        (hj.mono (inter_subset_inter_right _ interior_subset))
    let W : ι → Set S := fun i => if (F i ∩ interior N).Nonempty then interior N else ∅
    refine ⟨fun i => (F i \ {q}) ∪ W i, fun i => ⟨?_, ?_⟩, fun i j hij => ?_⟩
    · refine IsOpen.union (hopen _ fun x hx h => hx.2 ?_) ?_
      · exact Subtype.ext (h.trans hqp.symm)
      · by_cases h : (F i ∩ interior N).Nonempty
        · simp only [W, h, ite_true]; exact hN'
        · simp [W, h]
    · intro x hx
      by_cases hxq : x = q
      · subst hxq
        right
        have : (F i ∩ interior N).Nonempty := ⟨x, hx, hqN⟩
        simp [W, this, hqN]
      · exact Or.inl ⟨hx, hxq⟩
    · show Disjoint _ _
      rw [Set.disjoint_left]
      rintro x (⟨hxi, -⟩ | hxi) (⟨hxj, -⟩ | hxj)
      · exact Set.disjoint_left.1 (hdisj i j hij) hxi hxj
      · by_cases h : (F j ∩ interior N).Nonempty
        · simp only [W, h, ite_true] at hxj
          have hi : (F i ∩ interior N).Nonempty := ⟨x, hxi, hxj⟩
          exact hij (hsub i j hi h)
        · simp [W, h] at hxj
      · by_cases h : (F i ∩ interior N).Nonempty
        · simp only [W, h, ite_true] at hxi
          have hj : (F j ∩ interior N).Nonempty := ⟨x, hxj, hxi⟩
          exact hij (hsub i j h hj)
        · simp [W, h] at hxi
      · by_cases h : (F i ∩ interior N).Nonempty
        · simp only [W, h, ite_true] at hxi
          by_cases h' : (F j ∩ interior N).Nonempty
          · exact hij (hsub i j h h')
          · simp [W, h'] at hxj
        · simp [W, h] at hxi
  · push Not at hq
    refine ⟨F, fun i => ⟨hopen _ fun x _ h => hq x h, subset_rfl⟩, fun i j hij => hdisj i j hij⟩

end PiBase
