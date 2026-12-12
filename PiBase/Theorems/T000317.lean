module

public import Mathlib
public import PiBase.Properties.ScatteredSpace
public import PiBase.Properties.StronglyChoquetSpace

/-!
# T000317: Scattered ⇒ Strongly Choquet
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Scattered ⇒ Strongly Choquet -/
@[pibase topology T000317]
theorem stronglyChoquetSpace_of_scatteredSpace (X : Type*) [TopologicalSpace X] [ScatteredSpace X] :
    StronglyChoquetSpace X := by
  set D : Ordinal → Set X := iteratedDerivedSet univ with hD
  -- the fixed point of the derived set operator is empty
  obtain ⟨a, ha⟩ := iteratedDerivedSet_mem_fixedPoints (univ : Set X)
  have hDa : ∀ x, x ∉ D a := fun x hx ↦ by
    obtain ⟨y, hy, U, hU, hUy⟩ := ScatteredSpace.exists_isolated (D a) ⟨x, hx⟩
    have hacc : AccPt y (𝓟 (D a)) := by
      have : y ∈ relDerivedSet (D a) := (Function.mem_fixedPoints_iff.1 ha).symm ▸ hy
      exact this.1
    obtain ⟨z, hz, hzy⟩ := accPt_iff_nhds.1 hacc U
      (hU.mem_nhds (hUy.symm.subset rfl : y ∈ U ∩ D a).1)
    exact hzy (hUy.subset hz)
  have hlevel : ∀ x, ∃ γ, x ∈ D γ ∧ x ∉ D (γ + 1) := fun x ↦ by
    by_contra h
    push Not at h
    have : ∀ b, x ∈ D b := fun b ↦ by
      induction b using Ordinal.limitRecOn with
      | zero => simp [hD]
      | add_one b ih => exact h b ih
      | limit b hb ih =>
        simp only [hD, iteratedDerivedSet_limit hb, mem_iInter]
        exact ih
    exact hDa x (this a)
  choose γ hγ hγ' using hlevel
  have hV : ∀ x, ∃ V, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, y ≠ x → γ y < γ x := fun x ↦ by
    have hnacc : ¬AccPt x (𝓟 (D (γ x))) := fun hacc ↦ hγ' x <| by
      simp only [hD, iteratedDerivedSet_succ, relDerivedSet_apply]
      exact ⟨hacc, hγ x⟩
    rw [accPt_iff_nhds] at hnacc
    push Not at hnacc
    obtain ⟨U, hU, hUx⟩ := hnacc
    refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.2 hU, fun y hy hyx ↦ ?_⟩
    by_contra hle
    push Not at hle
    exact hyx (hUx y ⟨interior_subset hy, iteratedDerivedSet_antitone _ hle (hγ y)⟩)
  choose V hVo hxV hVlt using hV
  refine ⟨fun n h ↦ (h (Fin.last n)).2 ∩ V (h (Fin.last n)).1,
    fun n h hU hx ↦ ⟨hU.inter (hVo _), ⟨hx, hxV _⟩, inter_subset_left⟩, fun m hm hσ ↦ ?_⟩
  simp only [Fin.val_last] at hσ
  have hanti : Antitone fun n ↦ (m n).2 :=
    antitone_nat_of_succ_le fun n ↦ (hσ n).trans inter_subset_left
  set N := Function.argmin fun n ↦ γ (m n).1
  have hconst : ∀ n ≥ N, (m n).1 = (m N).1 := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      by_contra hne
      have hmem : (m (n + 1)).1 ∈ V (m N).1 := ih ▸ ((hσ n) (hm (n + 1)).2).2
      exact Function.not_lt_argmin (fun n ↦ γ (m n).1) (n + 1) (hVlt _ _ hmem hne)
  refine ⟨(m N).1, mem_iInter.2 fun n ↦ ?_⟩
  rcases le_total N n with h | h
  · exact hconst n h ▸ (hm n).2
  · exact hanti h (hm N).2

end PiBase
