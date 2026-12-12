module

public import Mathlib
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.LocallyRelativelyCompactSpace

/-!
# T000641: Locally relatively compact ∧ $T_0$ ∧ ¬Empty ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally relatively compact ∧ $T_0$ ∧ ¬Empty ⇒ Has a closed point -/
@[pibase topology T000641]
theorem hasClosedPoint_of_locallyRelativelyCompactSpace_of_t0Space_of_not_isEmpty (X : Type*)
    [TopologicalSpace X] [LocallyRelativelyCompactSpace X] [T0Space X] (h : ¬IsEmpty X) :
    HasClosedPoint X := by
  obtain ⟨x⟩ := not_isEmpty_iff.1 h
  obtain ⟨s, ⟨hs, hsc⟩, -⟩ := (LocallyRelativelyCompactSpace.hasBasis x).mem_iff.1
    (univ_mem : univ ∈ 𝓝 x)
  set Y := closure s with hY
  have hxY : x ∈ Y := subset_closure (mem_of_mem_nhds hs)
  have hchain : ∀ c ⊆ {A : Set X | IsClosed A ∧ A.Nonempty ∧ A ⊆ Y},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ lb ∈ {A : Set X | IsClosed A ∧ A.Nonempty ∧ A ⊆ Y}, ∀ s ∈ c, lb ⊆ s := by
    intro c hc hchain hne
    obtain ⟨A₀, hA₀⟩ := hne
    have : Nonempty c := ⟨⟨A₀, hA₀⟩⟩
    have hne' : (⋂ A : c, (A : Set X)).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_
        (fun A ↦ (hc A.2).2.1) (fun A ↦ hsc.of_isClosed_subset (hc A.2).1 (hc A.2).2.2)
        (fun A ↦ (hc A.2).1)
      intro A B
      rcases hchain.total A.2 B.2 with h | h
      · exact ⟨A, subset_rfl, h⟩
      · exact ⟨B, h, subset_rfl⟩
    refine ⟨⋂ A : c, (A : Set X), ⟨isClosed_iInter fun A ↦ (hc A.2).1, hne',
      (iInter_subset (fun A : c ↦ (A : Set X)) ⟨A₀, hA₀⟩).trans (hc hA₀).2.2⟩,
      fun A hA ↦ iInter_subset (fun A : c ↦ (A : Set X)) ⟨A, hA⟩⟩
  obtain ⟨A, -, hA⟩ := zorn_superset_nonempty {A : Set X | IsClosed A ∧ A.Nonempty ∧ A ⊆ Y}
    hchain Y ⟨isClosed_closure, ⟨x, hxY⟩, subset_rfl⟩
  obtain ⟨hAc, ⟨a, ha⟩, hAY⟩ := hA.prop
  have hcl : ∀ b ∈ A, closure {b} = A := fun b hb ↦
    (hA.eq_of_subset (t := closure {b}) ⟨isClosed_closure, ⟨b, subset_closure rfl⟩,
      closure_minimal (singleton_subset_iff.2 (hAY hb)) isClosed_closure⟩
      (hAc.closure_subset_iff.2 (singleton_subset_iff.2 hb)))
  refine ⟨⟨a, ?_⟩⟩
  have : A = {a} := by
    refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb ↦ ?_⟩
    have : closure {b} = closure {a} := (hcl b hb).trans (hcl a ha).symm
    exact (inseparable_iff_closure_eq.2 this).eq
  exact this ▸ hAc

end PiBase
