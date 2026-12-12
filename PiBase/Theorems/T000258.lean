module

public import Mathlib

/-!
# T000258: Regular ∧ Hereditarily Lindelöf ⇒ Perfectly normal
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Regular ∧ Hereditarily Lindelöf ⇒ Perfectly normal -/
@[pibase topology T000258]
theorem perfectlyNormalSpace_of_regularSpace_of_hereditarilyLindelofSpace (X : Type*)
    [TopologicalSpace X] [RegularSpace X] [HereditarilyLindelofSpace X] :
    PerfectlyNormalSpace X := by
  refine { closed_gdelta := fun F hF => ?_ }
  have hC : ∀ x : (Fᶜ : Set X), ∃ C ∈ 𝓝 (x : X), IsClosed C ∧ C ⊆ Fᶜ := fun x =>
    exists_mem_nhds_isClosed_subset (hF.isOpen_compl.mem_nhds x.2)
  choose C hCn hCc hCsub using hC
  obtain ⟨t, htc, ht⟩ := eq_open_union_countable (fun x => interior (C x))
    (fun _ => isOpen_interior)
  have hU : ⋃ x, interior (C x) = Fᶜ := by
    refine Subset.antisymm (iUnion_subset fun x => interior_subset.trans (hCsub x)) ?_
    intro y hy
    exact mem_iUnion.2 ⟨⟨y, hy⟩, mem_interior_iff_mem_nhds.2 (hCn ⟨y, hy⟩)⟩
  have : F = ⋂ x ∈ t, (C x)ᶜ := by
    refine Subset.antisymm (fun y hy => mem_iInter₂.2 fun x _ hyx => hCsub x hyx hy) ?_
    intro y hy
    by_contra hyF
    have : y ∈ ⋃ x ∈ t, interior (C x) := by rw [ht, hU]; exact hyF
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 this
    exact mem_iInter₂.1 hy x hx (interior_subset hyx)
  rw [this]
  exact .biInter htc fun x _ => (hCc x).isOpen_compl.isGδ

end PiBase
