module

public import Mathlib
public import PiBase.Properties.CollectionwiseNormalSpace

/-!
# T000213: Collectionwise normal ⇒ Normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Collectionwise normal ⇒ Normal -/
@[pibase topology T000213]
theorem normalSpace_of_collectionwiseNormalSpace (X : Type*) [TopologicalSpace X]
    [CollectionwiseNormalSpace X] :
    NormalSpace X := by
  refine ⟨fun s t hs ht hst ↦ ?_⟩
  let F : ULift.{u_1} Bool → Set X := fun b ↦ if b.down then s else t
  have hd : IsDiscreteFamily F := by
    intro x
    by_cases hx : x ∈ s
    · refine ⟨tᶜ, ht.isOpen_compl.mem_nhds (hst.notMem_of_mem_left hx), ?_⟩
      rintro ⟨⟨⟩ | ⟨⟩⟩ ⟨y, hy⟩ ⟨⟨⟩ | ⟨⟩⟩ ⟨z, hz⟩ <;> simp_all [F]
    · refine ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, ?_⟩
      rintro ⟨⟨⟩ | ⟨⟩⟩ ⟨y, hy⟩ ⟨⟨⟩ | ⟨⟩⟩ ⟨z, hz⟩ <;> simp_all [F]
  obtain ⟨U, hU, hdisj⟩ := CollectionwiseNormalSpace.exists_disjoint _ F
    (fun b ↦ by cases b with | up b => cases b <;> simpa [F]) hd
  refine ⟨U ⟨true⟩, U ⟨false⟩, (hU _).1, (hU _).1, by simpa [F] using (hU ⟨true⟩).2,
    by simpa [F] using (hU ⟨false⟩).2, hdisj (by simp)⟩


end PiBase
