module

public import Mathlib
public import PiBase.Properties.HasContractibleOpenBasis
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000553: Hereditarily connected ⇒ Locally contractible
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A nonempty space whose specialization preorder is total is contractible. -/
private theorem contractibleSpace_of_specializes_total {Y : Type*} [TopologicalSpace Y]
    [Nonempty Y]
    (h : ∀ x y : Y, x ⤳ y ∨ y ⤳ x) : ContractibleSpace Y := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let m : Y → Y := fun x ↦ if x ⤳ y₀ then y₀ else x
  have hm : ∀ U : Set Y, IsOpen U → ∀ x, (m x ∈ U ↔ x ∈ U ∧ y₀ ∈ U) := by
    intro U hU x
    by_cases hx : x ⤳ y₀
    · simp only [m, hx, ite_true]
      exact ⟨fun h0 ↦ ⟨hx.mem_open hU h0, h0⟩, And.right⟩
    · have hx' : y₀ ⤳ x := (h x y₀).resolve_left hx
      simp only [m, hx, ite_false]
      exact ⟨fun h0 ↦ ⟨h0, hx'.mem_open hU h0⟩, And.left⟩
  let H : unitInterval × Y → Y := fun p ↦
    if (p.1 : ℝ) < (2 : ℝ)⁻¹ then p.2 else if (p.1 : ℝ) = (2 : ℝ)⁻¹ then m p.2 else y₀
  have hH : Continuous H := by
    refine continuous_def.2 fun U hU ↦ ?_
    by_cases h0 : y₀ ∈ U
    · have : H ⁻¹' U = (univ ×ˢ U) ∪ ({t : unitInterval | (2 : ℝ)⁻¹ < (t : ℝ)} ×ˢ univ) := by
        ext ⟨t, x⟩
        simp only [mem_preimage, mem_union, mem_prod, mem_univ, true_and, and_true, mem_ofPred_eq,
          H]
        rcases lt_trichotomy (t : ℝ) ((2 : ℝ)⁻¹) with ht | ht | ht
        · simp [ht, ht.not_gt]
        · simp [ht, hm U hU, h0]
        · simp [ht.not_gt, ht.ne', ht, h0]
      rw [this]
      exact (isOpen_univ.prod hU).union
        ((isOpen_lt continuous_const continuous_subtypeVal).prod isOpen_univ)
    · have : H ⁻¹' U = {t : unitInterval | (t : ℝ) < (2 : ℝ)⁻¹} ×ˢ U := by
        ext ⟨t, x⟩
        simp only [mem_preimage, mem_prod, mem_ofPred_eq, H]
        rcases lt_trichotomy (t : ℝ) ((2 : ℝ)⁻¹) with ht | ht | ht
        · simp [ht]
        · simp [ht, hm U hU, h0]
        · simp [ht.not_gt, ht.ne', h0]
      rw [this]
      exact (isOpen_lt continuous_subtypeVal continuous_const).prod hU
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨y₀, ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun x ↦ by simp [H]
    map_one_left := fun x ↦ by norm_num [H] }⟩⟩

/-- Hereditarily connected ⇒ Locally contractible -/
@[pibase topology T000553]
theorem hasContractibleOpenBasis_of_hereditarilyConnectedSpace (X : Type*) [TopologicalSpace X]
    [HereditarilyConnectedSpace X] :
    HasContractibleOpenBasis X := by
  refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1) fun a U haU hU ↦
    ⟨U, ⟨hU, ?_⟩, haU, subset_rfl⟩⟩
  have : Nonempty U := ⟨⟨a, haU⟩⟩
  refine contractibleSpace_of_specializes_total fun x y ↦ ?_
  rcases HereditarilyConnectedSpace.specializes_total (x : X) y with h | h
  · exact .inl (Topology.IsInducing.subtypeVal.specializes_iff.1 h)
  · exact .inr (Topology.IsInducing.subtypeVal.specializes_iff.1 h)

end PiBase
