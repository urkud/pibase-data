module

public import Mathlib
public import PiBase.Properties.CutPointSpace
public import PiBase.Properties.HasClosedPoint

/-!
# T000639: Cut point space ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cut point space ⇒ Has a closed point -/
@[pibase topology T000639]
theorem hasClosedPoint_of_cutPointSpace (X : Type*) [TopologicalSpace X] [CutPointSpace X] :
    HasClosedPoint X := by
  have key : ∀ p : X, IsOpen ({p} : Set X) ∨ IsClosed ({p} : Set X) := by
    intro p
    by_contra hpc
    push Not at hpc
    refine CutPointSpace.not_isPreconnected p fun u v hu hv hcov hu' hv' ↦ ?_
    by_contra hdisj
    have hdisj' : ∀ z, z ∈ u → z ∈ v → z = p := fun z hzu hzv ↦ by
      by_contra hz
      exact hdisj ⟨z, hz, hzu, hzv⟩
    by_cases hpu : p ∈ u <;> by_cases hpv : p ∈ v
    · refine hpc.1 ?_
      have : u ∩ v = {p} := by
        ext z
        exact ⟨fun h ↦ hdisj' z h.1 h.2, fun h ↦ by rw [mem_singleton_iff.1 h]; exact ⟨hpu, hpv⟩⟩
      exact this ▸ hu.inter hv
    · have hdis : Disjoint u v := disjoint_left.2 fun z hzu hzv ↦ hpv (hdisj' z hzu hzv ▸ hzv)
      obtain ⟨a, ha, hau⟩ := hu'
      obtain ⟨b, hb, hbv⟩ := hv'
      have := PreconnectedSpace.isPreconnected_univ u v hu hv
        (fun z _ ↦ by by_cases hz : z = p
                      · exact Or.inl (hz ▸ hpu)
                      · exact hcov hz) ⟨a, mem_univ _, hau⟩ ⟨b, mem_univ _, hbv⟩
      obtain ⟨z, -, hzu, hzv⟩ := this
      exact hdis.le_bot ⟨hzu, hzv⟩
    · have hdis : Disjoint u v := disjoint_left.2 fun z hzu hzv ↦ hpu (hdisj' z hzu hzv ▸ hzu)
      obtain ⟨a, ha, hau⟩ := hu'
      obtain ⟨b, hb, hbv⟩ := hv'
      have := PreconnectedSpace.isPreconnected_univ u v hu hv
        (fun z _ ↦ by by_cases hz : z = p
                      · exact Or.inr (hz ▸ hpv)
                      · exact hcov hz) ⟨a, mem_univ _, hau⟩ ⟨b, mem_univ _, hbv⟩
      obtain ⟨z, -, hzu, hzv⟩ := this
      exact hdis.le_bot ⟨hzu, hzv⟩
    · refine hpc.2 ?_
      have : ({p}ᶜ : Set X) = u ∪ v := by
        ext z
        refine ⟨fun h ↦ hcov h, fun h ↦ fun hz ↦ ?_⟩
        rw [mem_singleton_iff.1 hz] at h
        rcases h with h | h
        · exact hpu h
        · exact hpv h
      rw [← isOpen_compl_iff, this]
      exact hu.union hv
  refine ⟨?_⟩
  by_contra hno
  push Not at hno
  have hopen : ∀ x : X, IsOpen ({x} : Set X) := fun x ↦ (key x).resolve_right (hno x)
  have : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 hopen
  obtain ⟨x⟩ := CutPointSpace.nonempty (X := X)
  have : Subsingleton X := PreconnectedSpace.trivial_of_discrete
  have : ({x}ᶜ : Set X) = ∅ := eq_empty_of_forall_notMem fun y hy ↦ hy (Subsingleton.elim y x)
  exact CutPointSpace.not_isPreconnected x (this ▸ isPreconnected_empty)

end PiBase
