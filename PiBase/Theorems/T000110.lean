module

public import Mathlib
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.WeaklyCountablyCompactSpace

/-!
# T000110: Normal ∧ Pseudocompact ⇒ Weakly countably compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Normal ∧ Pseudocompact ⇒ Weakly countably compact -/
@[pibase topology T000110]
theorem weaklyCountablyCompactSpace_of_normalSpace_of_pseudocompactSpace (X : Type*)
    [TopologicalSpace X] [NormalSpace X] [PseudocompactSpace X] :
    WeaklyCountablyCompactSpace X := by
  refine ⟨fun A hA ↦ ?_⟩
  by_contra! h
  have h' : ∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ A, y = x := fun x ↦ by
    have := h x
    rw [accPt_iff_nhds] at this
    push Not at this
    exact this
  let e := hA.natEmbedding A
  let a : ℕ → X := fun n ↦ e n
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  have haA : ∀ n, a n ∈ A := fun n ↦ (e n).2
  have hemb : IsClosedEmbedding a := by
    refine ⟨⟨isInducing_iff_nhds.2 fun n ↦ ?_, ha⟩, ?_⟩
    · rw [nhds_discrete]
      refine le_antisymm (map_le_iff_le_comap.1 ?_) ?_
      · rw [map_pure]
        exact pure_le_nhds _
      · obtain ⟨U, hU, hUA⟩ := h' (a n)
        exact le_pure_iff.2 (mem_comap.2 ⟨U, hU, fun m hm ↦ ha (hUA _ ⟨hm, haA m⟩)⟩)
    · refine isClosed_of_closure_subset fun y hy ↦ ?_
      obtain ⟨U, hU, hUA⟩ := h' y
      obtain ⟨_, hzU, ⟨n, rfl⟩⟩ := mem_closure_iff_nhds.1 hy U hU
      exact ⟨n, hUA _ ⟨hzU, haA n⟩⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension hemb
    ⟨((↑) : ℕ → ℝ), continuous_of_discreteTopology⟩
  obtain ⟨C, hC⟩ := PseudocompactSpace.bounded g
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hgn : g (a n) = n := DFunLike.congr_fun hg n
  have := hC (a n)
  rw [hgn, Nat.abs_cast] at this
  linarith


end PiBase
