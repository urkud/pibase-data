module

public import Mathlib
public import PiBase.Properties.StoneSpace

/-!
# T000530: Spectral ∧ $T_1$ ⇒ Stone space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Spectral ∧ $T_1$ ⇒ Stone space -/
@[pibase topology T000530]
theorem stoneSpace_of_spectralSpace_of_t1Space (X : Type*) [TopologicalSpace X] [SpectralSpace X]
    [T1Space X] :
    StoneSpace X := by
  have hqs := QuasiSeparatedSpace.inter_isCompact (α := X)
  have hb := PrespectralSpace.isTopologicalBasis (X := X)
  have : T2Space X := by
    refine ⟨fun x y hxy ↦ ?_⟩
    let ι := {p : Set X × Set X // IsOpen p.1 ∧ IsCompact p.1 ∧ x ∈ p.1 ∧
      IsOpen p.2 ∧ IsCompact p.2 ∧ y ∈ p.2}
    have : Nonempty ι := ⟨⟨(univ, univ), by simp [isCompact_univ]⟩⟩
    let t : ι → Set (WithConstructibleTopology X) := fun i ↦
      {z | z.ofTopology ∈ i.1.1 ∩ i.1.2}
    have htc : ∀ i, IsClosed (t i) := fun i ↦ by
      rw [WithConstructibleTopology.isClosed_iff]
      obtain ⟨h1, h2, -, h4, h5, -⟩ := i.2
      exact (hqs _ _ h1 h2 h4 h5).isClosed_constructibleTopology_of_isOpen (h1.inter h4)
    have hspec : ∀ z : X, (∀ U, IsOpen U → IsCompact U → x ∈ U → z ∈ U) → z ⤳ x := by
      intro z hz
      refine specializes_iff_forall_open.2 fun W hW hxW ↦ ?_
      obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUW⟩ := hb.exists_subset_of_mem_open hxW hW
      exact hUW (hz U hUo hUc hxU)
    have hspec' : ∀ z : X, (∀ U, IsOpen U → IsCompact U → y ∈ U → z ∈ U) → z ⤳ y := by
      intro z hz
      refine specializes_iff_forall_open.2 fun W hW hxW ↦ ?_
      obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUW⟩ := hb.exists_subset_of_mem_open hxW hW
      exact hUW (hz U hUo hUc hxU)
    have hst : Disjoint univ (⋂ i, t i) := by
      rw [univ_disjoint, eq_empty_iff_forall_notMem]
      intro z hz
      simp only [mem_iInter] at hz
      have h1 : z.ofTopology ⤳ x := hspec _ fun U hUo hUc hxU ↦
        (hz ⟨(U, univ), hUo, hUc, hxU, isOpen_univ, isCompact_univ, trivial⟩).1
      have h2 : z.ofTopology ⤳ y := hspec' _ fun U hUo hUc hxU ↦
        (hz ⟨(univ, U), isOpen_univ, isCompact_univ, trivial, hUo, hUc, hxU⟩).2
      exact hxy (h1.eq.symm.trans h2.eq)
    have hdt : Directed (· ⊇ ·) t := by
      rintro ⟨⟨U, V⟩, hU1, hU2, hU3, hV1, hV2, hV3⟩ ⟨⟨U', V'⟩, hU1', hU2', hU3', hV1', hV2', hV3'⟩
      refine ⟨⟨(U ∩ U', V ∩ V'), hU1.inter hU1', hqs _ _ hU1 hU2 hU1' hU2', ⟨hU3, hU3'⟩,
        hV1.inter hV1', hqs _ _ hV1 hV2 hV1' hV2', ⟨hV3, hV3'⟩⟩, ?_, ?_⟩ <;>
      · intro z hz
        simp only [t, mem_ofPred_eq, mem_inter_iff] at hz ⊢
        tauto
    obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_family_closed t htc hst hdt
    obtain ⟨hU1, -, hU3, hV1, -, hV3⟩ := i.2
    refine ⟨i.1.1, i.1.2, hU1, hV1, hU3, hV3, Set.disjoint_left.2 fun z hzU hzV ↦ ?_⟩
    exact Set.disjoint_left.1 hi (mem_univ (WithTopology.toTopology (constructibleTopology X) z))
      (show z ∈ i.1.1 ∩ i.1.2 from ⟨hzU, hzV⟩)
  exact {}

end PiBase
