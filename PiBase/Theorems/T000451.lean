module

public import Mathlib
public import PiBase.Properties.CardinalityLtContinuum
public import PiBase.Properties.LocallyInjectivelyPathConnectedSpace

/-!
# T000451: Indiscrete ∧ ¬Cardinality $\lt\mathfrak c$ ⇒ Locally injectively path connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

open scoped Cardinal

universe u in
/-- An indiscrete space of cardinality at least `𝔠` is injectively path connected. -/
theorem injectivelyPathConnectedSpace_of_indiscrete_aux (Y : Type u) [TopologicalSpace Y]
    [IndiscreteTopology Y] (hY : 𝔠 ≤ #Y) : InjectivelyPathConnectedSpace Y := by
  classical
  refine ⟨fun x y hxy ↦ ?_⟩
  set S : Set Y := {x, y}ᶜ
  have : Infinite Y := Cardinal.infinite_iff.2 (Cardinal.aleph0_le_continuum.trans hY)
  have hS : Cardinal.lift.{u} #unitInterval ≤ Cardinal.lift.{0} #S := by
    have h1 : Cardinal.lift.{u} #unitInterval = 𝔠 := by
      rw [show #unitInterval = 𝔠 from Cardinal.mk_Icc_real zero_lt_one, Cardinal.lift_continuum]
    have h2 : #S = #Y := Cardinal.mk_compl_of_infinite _ <|
      ((Cardinal.mk_set_lt_aleph0_iff.2 (toFinite _)).trans_le
        Cardinal.aleph0_le_continuum).trans_le hY
    rw [h1, Cardinal.lift_uzero, h2]; exact hY
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.1 hS
  have hg : ∀ t, (g t : Y) ≠ x ∧ (g t : Y) ≠ y := fun t ↦ by
    have := (g t).2
    simp only [S, mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at this
    exact this
  let f : unitInterval → Y := fun t ↦ if t = 0 then x else if t = 1 then y else g t
  refine ⟨⟨⟨f, continuous_of_indiscreteTopology⟩, by simp [f], by simp [f]⟩, ?_⟩
  intro a b h
  change f a = f b at h
  simp only [f] at h
  split_ifs at h with ha0 ha1 hb0 hb1 hb0 hb1 hb0 hb1 <;>
    first
    | (subst_vars; rfl)
    | exact absurd h hxy
    | exact absurd h.symm hxy
    | exact absurd h (hg _).1.symm
    | exact absurd h (hg _).2.symm
    | exact absurd h.symm (hg _).1.symm
    | exact absurd h.symm (hg _).2.symm
    | exact g.injective (Subtype.ext h)

/-- Indiscrete ∧ ¬Cardinality $\lt\mathfrak c$ ⇒ Locally injectively path connected -/
@[pibase topology T000451]
theorem locallyInjectivelyPathConnectedSpace_of_indiscreteTopology_of_not_cardinalityLtContinuum
    (X : Type*) [TopologicalSpace X] [IndiscreteTopology X] (h : ¬CardinalityLtContinuum X) :
    LocallyInjectivelyPathConnectedSpace X := by
  have hX : 𝔠 ≤ #X := not_lt.1 fun h' ↦ h ⟨h'⟩
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1) fun a u hau hu ↦ ?_⟩
  rcases (IndiscreteTopology.isOpen_iff u).1 hu with rfl | rfl
  · exact hau.elim
  refine ⟨univ, ⟨isOpen_univ, ?_⟩, hau, subset_rfl⟩
  exact injectivelyPathConnectedSpace_of_indiscrete_aux _ (by rwa [Cardinal.mk_univ])

end PiBase
