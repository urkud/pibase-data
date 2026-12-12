module

public import Mathlib
public import PiBase.Properties.SemimetrizableSpace
public import PiBase.Properties.SymmetrizableSpace

/-!
# T000624: Semimetrizable ⇒ Symmetrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Semimetrizable ⇒ Symmetrizable -/
@[pibase topology T000624]
theorem symmetrizableSpace_of_semimetrizableSpace (X : Type*) [TopologicalSpace X]
    [SemimetrizableSpace X] :
    SymmetrizableSpace X := by
  obtain ⟨d, h0, h1, h2, hb⟩ := SemimetrizableSpace.exists_semimetric (X := X)
  refine ⟨d, h0, h1, h2, fun U => ?_⟩
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ => ?_
  rw [(hb x).mem_iff]

end PiBase
