module

public import Mathlib
public import PiBase.Lemmas.Transfinite
public import PiBase.Properties.PseudoradialSpace

/-!
# T000207: Sequential ⇒ Pseudoradial
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequential ⇒ Pseudoradial -/
@[pibase topology T000207]
theorem pseudoradialSpace_of_sequentialSpace (X : Type*) [TopologicalSpace X] [SequentialSpace X] :
    PseudoradialSpace X := by
  refine ⟨fun A hA ↦ IsSeqClosed.isClosed fun u p hu hlim ↦ ?_⟩
  obtain ⟨ι, _, _, _, _, s, hs, hlim'⟩ := exists_transfinite_of_seq.{u_1} hlim
  refine hA ι s p (fun i ↦ ?_) hlim'
  obtain ⟨n, hn⟩ := hs i
  exact hn ▸ hu n


end PiBase
