module

public import Mathlib
public import PiBase.Lemmas.PSpace
public import PiBase.Properties.PSpace

/-!
# T000395: P-space ∧ Lindelöf ∧ $T_2$ ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- P-space ∧ Lindelöf ∧ $T_2$ ⇒ Normal -/
@[pibase topology T000395]
theorem normalSpace_of_pSpace_of_lindelofSpace_of_t2Space (X : Type*) [TopologicalSpace X]
    [PSpace X] [LindelofSpace X] [T2Space X] :
    NormalSpace X := by
  have : RegularSpace X := by
    refine .of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hs
    have hsep : ∀ y : (Uᶜ : Set X), ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ x ∈ A ∧
        (y : X) ∈ B ∧ Disjoint A B := fun y ↦
      t2_separation fun h ↦ y.2 (h ▸ hxU)
    choose A B hA hB hxA hyB hAB using hsep
    obtain ⟨r, hr, hcov⟩ := hUo.isClosed_compl.isLindelof.elim_countable_subcover B hB
      fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, hyB _⟩
    refine ⟨(⋃ i ∈ r, B i)ᶜ, ?_, (isOpen_biUnion fun i _ ↦ hB i).isClosed_compl, ?_⟩
    · refine mem_of_superset ((PSpace.isOpen_biInter hr fun i _ ↦ hA i).mem_nhds
        (mem_iInter₂.2 fun i _ ↦ hxA i)) ?_
      intro z hz hz'
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
      exact Set.disjoint_left.1 (hAB i) (mem_iInter₂.1 hz i hi) hzi
    · intro z hz
      by_contra hzU
      exact hz (hcov (fun h ↦ hzU (hUs h)))
  infer_instance

end PiBase
