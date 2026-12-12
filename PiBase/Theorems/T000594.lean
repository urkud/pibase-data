module

public import Mathlib
public import PiBase.Properties.HasGenericPoint

/-!
# T000594: Quasi-sober ∧ Hyperconnected ∧ ¬Empty ⇒ Has a generic point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Quasi-sober ∧ Hyperconnected ∧ ¬Empty ⇒ Has a generic point -/
@[pibase topology T000594]
theorem hasGenericPoint_of_quasiSober_of_preirreducibleSpace_of_not_isEmpty (X : Type*)
    [TopologicalSpace X] [QuasiSober X] [PreirreducibleSpace X] (h : ¬IsEmpty X) :
    HasGenericPoint X := by
  have : Nonempty X := not_isEmpty_iff.1 h
  obtain ⟨p, hp⟩ := QuasiSober.sober (S := (univ : Set X))
    ⟨univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
    isClosed_univ
  exact ⟨⟨p, hp⟩⟩

end PiBase
