module

public import Mathlib
public import PiBase.Properties.HasGenericPoint
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000609: Has a generic point ∧ $T_0$ ∧ Alexandrov ⇒ Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ∧ $T_0$ ∧ Alexandrov ⇒ Has an isolated point -/
@[pibase topology T000609]
theorem hasIsolatedPoint_of_hasGenericPoint_of_t0Space_of_alexandrovDiscrete (X : Type*)
    [TopologicalSpace X] [HasGenericPoint X] [T0Space X] [AlexandrovDiscrete X] :
    HasIsolatedPoint X := by
  obtain ⟨g, hg⟩ := HasGenericPoint.exists_genericPoint (X := X)
  have hd : Dense ({g} : Set X) := by rw [dense_iff_closure_eq]; exact hg
  have h : nhdsKer {g} = ({g} : Set X) := by
    refine subset_antisymm (fun y hy => ?_) (subset_nhdsKer)
    rw [mem_singleton_iff]
    have : Inseparable y g := by
      rw [inseparable_iff_forall_isOpen]
      intro U hU
      constructor
      · intro hyU
        obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty U hU ⟨y, hyU⟩
        rw [mem_singleton_iff] at hz'; subst hz'; exact hz
      · intro hgU
        exact (nhdsKer_subset_iff.2 ⟨U, hU, singleton_subset_iff.2 hgU, subset_rfl⟩) hy
    exact this.eq
  exact ⟨g, h ▸ isOpen_nhdsKer⟩

end PiBase
