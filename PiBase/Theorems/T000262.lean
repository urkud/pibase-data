module

public import Mathlib

/-!
# T000262: $R_1$ ∧ Hyperconnected ⇒ Indiscrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $R_1$ ∧ Hyperconnected ⇒ Indiscrete -/
@[pibase topology T000262]
theorem indiscreteTopology_of_r1Space_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [R1Space X] [PreirreducibleSpace X] :
    IndiscreteTopology X := by
  refine .of_forall_inseparable fun x y => ?_
  rcases specializes_or_disjoint_nhds x y with h | h
  · exact h.inseparable
  · exfalso
    obtain ⟨U, hU, V, hV, hUV⟩ := (Filter.disjoint_iff).1 h
    obtain ⟨U', hU'U, hU'o, hxU'⟩ := mem_nhds_iff.1 hU
    obtain ⟨V', hV'V, hV'o, hyV'⟩ := mem_nhds_iff.1 hV
    obtain ⟨z, -, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ U' V' hU'o hV'o
      ⟨x, trivial, hxU'⟩ ⟨y, trivial, hyV'⟩
    exact Set.disjoint_left.1 hUV (hU'U hzU) (hV'V hzV)

end PiBase
