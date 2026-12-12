module

public import Mathlib
public import PiBase.Lemmas.Transfinite
public import PiBase.Properties.GOSpace
public import PiBase.Properties.RadialSpace

/-!
# T000216: GO-space ⇒ Radial
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

universe u in
/-- In a linearly ordered space where `p` has a base of order-convex neighborhoods and
`{a}ᶜ ∈ 𝓝 p` for `a ≠ p`, a point in the closure of the part of `A` to the left of `p` is the
limit of a transfinite sequence in `A`. -/
lemma radial_aux {Y : Type u} [TopologicalSpace Y] [LinearOrder Y] {A : Set Y} {p : Y}
    (hT1 : ∀ a, a ≠ p → {a}ᶜ ∈ 𝓝 p)
    (hGO : (𝓝 p).HasBasis (fun s ↦ s ∈ 𝓝 p ∧ s.OrdConnected) id)
    (hp : p ∈ closure (A ∩ Iio p)) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : NoMaxOrder ι) (_ : Nonempty ι)
      (s : ι → Y), (∀ i, s i ∈ A) ∧ Tendsto s atTop (𝓝 p) := by
  set B := A ∩ Iio p
  have key : ∀ V ∈ 𝓝 p, ∃ c ∈ B, Icc c p ⊆ V := by
    intro V hV
    obtain ⟨W, ⟨hW, hWc⟩, hWV⟩ := hGO.mem_iff.1 hV
    obtain ⟨c, hcW, hcB⟩ := mem_closure_iff_nhds.1 hp W hW
    exact ⟨c, hcB, (hWc.out hcW (mem_of_mem_nhds hW)).trans hWV⟩
  have hnomax : ∀ a ∈ B, ∃ c ∈ B, a < c := by
    intro a ha
    obtain ⟨c, hc, hcV⟩ := key _ (hT1 a ha.2.ne)
    by_contra! H
    exact hcV ⟨H c hc, ha.2.le⟩ rfl
  let r := @WellOrderingRel B
  let S : Set B := {a | ∀ b, r b a → b < a}
  have hS : IsCofinal S := isCofinal_setOfPred_imp_lt r
  have hlt : ∀ a b : S, a < b → r a b := by
    intro a b hab
    rcases trichotomous_of r a.1 b.1 with h | h | h
    · exact h
    · exact absurd (Subtype.ext h ▸ hab) (lt_irrefl _)
    · exact absurd (a.2 b.1 h) (not_lt.2 hab.le)
  have hwf : WellFoundedLT S :=
    ⟨(Subrelation.wf (fun {a b} h ↦ hlt a b h)
      (InvImage.wf Subtype.val (WellOrderingRel.isWellOrder (α := B)).wf)).apply⟩
  obtain ⟨c0, hc0, -⟩ := key univ univ_mem
  obtain ⟨b0, hb0, -⟩ := hS ⟨c0, hc0⟩
  have hnm : NoMaxOrder S := ⟨fun a ↦ by
    obtain ⟨c, hcB, hac⟩ := hnomax a.1.1 a.1.2
    obtain ⟨b, hb, hcb⟩ := hS ⟨c, hcB⟩
    exact ⟨⟨b, hb⟩, show a.1 < b from
      lt_of_lt_of_le (show a.1 < ⟨c, hcB⟩ from hac) hcb⟩⟩
  have hne : Nonempty S := ⟨⟨b0, hb0⟩⟩
  refine ⟨S, inferInstance, hwf, hnm, hne, fun i ↦ i.1.1, fun i ↦ i.1.2.1, ?_⟩
  intro V hV
  rw [mem_map, mem_atTop_sets]
  obtain ⟨c, hcB, hcV⟩ := key V hV
  obtain ⟨b, hb, hcb⟩ := hS ⟨c, hcB⟩
  exact ⟨⟨b, hb⟩, fun i hi ↦ hcV ⟨(show (⟨c, hcB⟩ : B) ≤ i.1 from hcb.trans hi), i.1.2.2.le⟩⟩

/-- GO-space ⇒ Radial -/
@[pibase topology T000216]
theorem radialSpace_of_goSpace (X : Type*) [TopologicalSpace X] [GOSpace X] :
    RadialSpace X := by
  obtain ⟨lo, hGO⟩ := GOSpace.exists_order (X := X)
  refine ⟨fun A p hp ↦ ?_⟩
  by_cases hpA : p ∈ A
  · obtain ⟨ι, i1, i2, i3, i4, s, hs, hlim⟩ :=
      exists_transfinite_of_seq.{u_1} (tendsto_const_nhds (x := p) (f := atTop (α := ℕ)))
    exact ⟨ι, i1, i2, i3, i4, s, fun i ↦ by obtain ⟨n, hn⟩ := hs i; exact hn ▸ hpA, hlim⟩
  have hT1 : ∀ a, a ≠ p → {a}ᶜ ∈ 𝓝 p := fun a ha ↦ compl_singleton_mem_nhds ha.symm
  have hA : A = A ∩ Iio p ∪ A ∩ Ioi p := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Iio, mem_Ioi, ← and_or_left]
    exact ⟨fun hx ↦ ⟨hx, lt_or_gt_of_ne fun h ↦ hpA (h ▸ hx)⟩, And.left⟩
  rw [hA, closure_union] at hp
  rcases hp with hp | hp
  · exact radial_aux hT1 (hGO p) hp
  · have hGO' : (𝓝 (OrderDual.toDual p)).HasBasis
        (fun s : Set Xᵒᵈ ↦ s ∈ 𝓝 (OrderDual.toDual p) ∧ s.OrdConnected) id :=
      (hGO p).congr (fun s ↦ and_congr_right' (ordConnected_dual (s := s)).symm)
        fun _ _ ↦ rfl
    obtain ⟨ι, i1, i2, i3, i4, s, hs, hlim⟩ := radial_aux (Y := Xᵒᵈ)
      (A := OrderDual.ofDual ⁻¹' A) (p := OrderDual.toDual p) hT1 hGO' hp
    exact ⟨ι, i1, i2, i3, i4, OrderDual.ofDual ∘ s, hs, hlim⟩


end PiBase
