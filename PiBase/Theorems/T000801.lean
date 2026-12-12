module

public import Mathlib
public import PiBase.Lemmas.Developable
public import PiBase.Properties.DevelopableSpace

/-!
# T000801: Second countable ∧ Countable ∧ $R_0$ ⇒ Developable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Second countable ∧ Countable ∧ $R_0$ ⇒ Developable -/
@[pibase topology T000801]
theorem developableSpace_of_secondCountableTopology_of_countable_of_r0Space (X : Type*)
    [TopologicalSpace X] [SecondCountableTopology X] [Countable X] [R0Space X] :
    DevelopableSpace X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact developableSpace_of_forall_exists (fun _ _ => ∅) (fun _ _ => isOpen_empty)
      (fun _ x => isEmptyElim x) (fun x => isEmptyElim x)
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis X
  set P : Set (Set X × X) := {p | p.1 ∈ B ∧ p.2 ∈ p.1} with hP
  have hPc : P.Countable :=
    (hBc.prod countable_univ).mono fun p hp => (⟨hp.1, mem_univ _⟩ : p ∈ B ×ˢ univ)
  have hPne : P.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨U, hU, hxU, -⟩ := hB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨(U, x), hU, hxU⟩
  obtain ⟨f, hf⟩ := hPc.exists_eq_range hPne
  have hmem : ∀ n, (f n).1 ∈ B ∧ (f n).2 ∈ (f n).1 := fun n => by
    have : f n ∈ P := by rw [hf]; exact mem_range_self n
    exact this
  classical
  refine developableSpace_of_forall_exists
    (fun n y => if y ∈ closure {(f n).2} then (f n).1 else (closure {(f n).2})ᶜ)
    (fun n y => ?_) (fun n y => ?_) (fun x t ht => ?_)
  · split_ifs
    · exact hB.isOpen (hmem n).1
    · exact isClosed_closure.isOpen_compl
  · have hsub : closure {(f n).2} ⊆ (f n).1 := fun z hz =>
      (specializes_iff_mem_closure.2 hz).symm.mem_open (hB.isOpen (hmem n).1) (hmem n).2
    split_ifs with h
    · exact hsub h
    · exact h
  · obtain ⟨V, hVt, hVo, hxV⟩ := mem_nhds_iff.1 ht
    obtain ⟨U, hU, hxU, hUV⟩ := hB.exists_subset_of_mem_open hxV hVo
    have : (U, x) ∈ range f := by rw [← hf]; exact ⟨hU, hxU⟩
    obtain ⟨n, hn⟩ := this
    refine ⟨n, fun y hy => ?_⟩
    rw [hn] at hy ⊢
    dsimp only at hy ⊢
    split_ifs at hy ⊢ with h
    · exact hUV.trans hVt
    · exact absurd (subset_closure rfl) hy

end PiBase
