module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.OrdinalSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.DoorSpace
public import PiBase.Spaces.OrdinalOmegaPlusOmegaPlusOne

/-!
# Traits of `OrdinalOmegaPlusOmegaPlusOne` (S000034)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Ordinal Order
open scoped Cardinal

namespace PiBase.OrdinalOmegaPlusOmegaPlusOne

/-- S000034 has P000016. -/
@[pibase_trait]
theorem compactSpace : CompactSpace OrdinalOmegaPlusOmegaPlusOne :=
  isCompact_iff_compactSpace.1 (by
    have := isCompact_Icc (a := (0 : Ordinal.{0})) (b := ω + ω)
    rwa [← bot_eq_zero, Icc_bot] at this)

/-- S000034 has P000126 false. -/
@[pibase_trait]
theorem not_doorSpace : ¬DoorSpace OrdinalOmegaPlusOmegaPlusOne := by
  rintro ⟨h⟩
  have hωω : ω < ω + ω := lt_add_of_pos_right _ omega0_pos
  set s : Set OrdinalOmegaPlusOmegaPlusOne := {x | x.val < ω ∨ x.val = ω + ω}
  rcases h s with hs | hs
  · obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 hs
    have htop : ω + ω ∈ t := by
      have : (⟨ω + ω, le_rfl⟩ : OrdinalOmegaPlusOmegaPlusOne) ∈ s := Or.inr rfl
      rw [← hts] at this
      exact this
    obtain ⟨a, ha, hat⟩ := SuccOrder.isOpen_iff.1 ht _ htop
      (isSuccLimit_add ω isSuccLimit_omega0)
    obtain ⟨c, hc, hac⟩ := (lt_add_iff_of_isSuccLimit isSuccLimit_omega0).1 ha
    have hb : ω + succ c < ω + ω := (add_lt_add_iff_left ω).2 (isSuccLimit_omega0.succ_lt hc)
    have hbt : ω + succ c ∈ t := hat ⟨hac.trans ((add_lt_add_iff_left ω).2 (lt_succ c)), hb⟩
    have : (⟨ω + succ c, hb.le⟩ : OrdinalOmegaPlusOmegaPlusOne) ∈ s := by
      rw [← hts]; exact hbt
    rcases this with h1 | h1
    · exact (le_self_add (a := ω) (b := succ c)).not_gt h1
    · exact hb.ne h1
  · obtain ⟨t, ht, hts⟩ := isClosed_induced_iff.1 hs
    have hn : ∀ n : ℕ, (n : Ordinal) ∈ t := fun n ↦ by
      have : (⟨n, (natCast_lt_omega0 n).le.trans (le_self_add)⟩ :
          OrdinalOmegaPlusOmegaPlusOne) ∈ s := Or.inl (natCast_lt_omega0 n)
      rw [← hts] at this
      exact this
    have hω := Ordinal.isClosed_iff_iSup.1 ht ⟨0⟩ Nat.cast hn
    rw [iSup_natCast] at hω
    have : (⟨ω, hωω.le⟩ : OrdinalOmegaPlusOmegaPlusOne) ∈ s := by
      rw [← hts]; exact hω
    rcases this with h1 | h1
    · exact lt_irrefl _ h1
    · exact hωω.ne h1

/-- S000034 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite OrdinalOmegaPlusOmegaPlusOne where
  toCountable := by
    have : (Iic (ω + ω) : Set Ordinal.{0}).Countable := by
      rw [← insert_Iio]
      refine Countable.insert _ ?_
      rw [← countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Ordinal.cardinalMk_Iio]
      simp
    exact this.to_subtype
  toInfinite := Infinite.of_injective
    (fun n : ℕ ↦ (⟨n, (natCast_lt_omega0 n).le.trans (le_self_add)⟩ :
      OrdinalOmegaPlusOmegaPlusOne))
    fun m n h ↦ by simpa using congrArg Subtype.val h

/-- S000034 has P000190. -/
@[pibase_trait]
theorem ordinalSpace : OrdinalSpace OrdinalOmegaPlusOmegaPlusOne :=
  ⟨⟨inferInstance, inferInstance, orderTopology_of_ordConnected (t := Iic (ω + ω))⟩⟩

end PiBase.OrdinalOmegaPlusOmegaPlusOne
