module

public import Mathlib
public import PiBase.Properties.HasGroupTopology

/-!
# Lemmas about group structures and group topologies
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase

universe u

/-- Every nonempty type carries a group structure. -/
theorem nonempty_group_of_nonempty (α : Type u) [Nonempty α] : Nonempty (Group α) := by
  rcases finite_or_infinite α with h | h
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
    have : NeZero n := ⟨by rintro rfl; exact (e (Classical.arbitrary α)).elim0⟩
    exact ⟨(e.trans Multiplicative.ofAdd).group⟩
  · have : #(FreeGroup α) = #α := by
      rw [Cardinal.mk_freeGroup, max_eq_left (Cardinal.aleph0_le_mk α)]
    obtain ⟨e⟩ := Cardinal.eq.1 this.symm
    exact ⟨e.group⟩

/-- A space homeomorphic to a topological group has a group topology. -/
theorem HasGroupTopology.of_homeomorph {X G : Type*} [TopologicalSpace X] [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] (e : X ≃ₜ G) : HasGroupTopology X := by
  let : Group X := e.toEquiv.group
  refine ⟨⟨this, { continuous_mul := ?_, continuous_inv := ?_ }⟩⟩
  · exact e.symm.continuous.comp
      ((e.continuous.comp continuous_fst).mul (e.continuous.comp continuous_snd))
  · exact e.symm.continuous.comp e.continuous.inv

end PiBase
