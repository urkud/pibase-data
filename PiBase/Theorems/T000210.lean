module

public import Mathlib
public import PiBase.Lemmas.Transfinite
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.PseudoradialSpace

/-!
# T000210: Locally countable ∧ Pseudoradial ⇒ Sequential
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally countable ∧ Pseudoradial ⇒ Sequential -/
@[pibase topology T000210]
theorem sequentialSpace_of_locallyCountableSpace_of_pseudoradialSpace (X : Type*)
    [TopologicalSpace X] [LocallyCountableSpace X] [PseudoradialSpace X] :
    SequentialSpace X := by
  refine ⟨fun A hA ↦ PseudoradialSpace.isClosed A fun ι _ _ _ _ s p hs hlim ↦ ?_⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hpU, -⟩ :=
    (LocallyCountableSpace.isTopologicalBasis (X := X)).exists_subset_of_mem_open
      (mem_univ p) isOpen_univ
  have hev : ∀ᶠ i in atTop, s i ∈ A ∩ U :=
    (hlim.eventually (hUo.mem_nhds hpU)).mono fun i hi ↦ ⟨hs i, hi⟩
  obtain ⟨u, hu, hulim⟩ := exists_seq_of_transfinite_of_countable (hUc.mono inter_subset_right)
    hev hlim
  exact hA (fun n ↦ (hu n).1.1) hulim


end PiBase
