module

public import Mathlib

/-!
# Lemmas about well-orders with the order topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [LinearOrder X] [WellFoundedLT X]

/-- In a well-order, a set bounded above has a least upper bound. -/
theorem exists_isLUB_of_wellFoundedLT {S : Set X} (hb : BddAbove S) :
    ∃ w, IsLUB S w := by
  obtain ⟨w, hw, hmin⟩ := wellFounded_lt.has_min (upperBounds S) hb
  refine ⟨w, hw, fun z hz ↦ ?_⟩
  by_contra h
  exact hmin z hz (not_le.mp h)

variable [TopologicalSpace X] [OrderTopology X]

/-- In a well-order with the order topology, initial closed intervals are open. -/
theorem isOpen_Iic_of_wellFoundedLT (x : X) : IsOpen (Iic x) := by
  by_cases h : (Ioi x).Nonempty
  · obtain ⟨y, hy, hmin⟩ := wellFounded_lt.has_min (Ioi x) h
    convert isOpen_Iio (a := y) using 1
    ext z
    simp only [mem_Iic, mem_Iio]
    refine ⟨fun hz ↦ hz.trans_lt hy, fun hz ↦ ?_⟩
    by_contra hzx
    exact hmin z (not_le.mp hzx) hz
  · convert isOpen_univ
    ext z
    simp only [mem_Iic, mem_univ, iff_true]
    by_contra hz
    exact h ⟨z, not_le.mp hz⟩

/-- In a well-order with the order topology, a point with a predecessor (or a minimal point)
is isolated: if `Ioo y x` is empty for some `y < x`, or `Iio x` is empty, then `{x}` is open. -/
theorem isOpen_singleton_of_wellFoundedLT {x : X} (h : (Iio x).Nonempty → ∃ y < x, Ioo y x = ∅) :
    IsOpen ({x} : Set X) := by
  by_cases hx : (Iio x).Nonempty
  · obtain ⟨y, hyx, hy⟩ := h hx
    convert (isOpen_Ioi (a := y)).inter (isOpen_Iic_of_wellFoundedLT x) using 1
    ext z
    simp only [mem_singleton_iff, mem_inter_iff, mem_Ioi, mem_Iic]
    refine ⟨by rintro rfl; exact ⟨hyx, le_rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · exact absurd (show z ∈ Ioo y x from ⟨h1, h2⟩) (by simp [hy])
    · exact h2
  · convert isOpen_Iic_of_wellFoundedLT x using 1
    ext z
    simp only [mem_singleton_iff, mem_Iic]
    refine ⟨by rintro rfl; rfl, fun hz ↦ ?_⟩
    rcases hz.lt_or_eq with hz | hz
    · exact absurd ⟨z, hz⟩ hx
    · exact hz

/-- In a well-order with the order topology, a non-isolated point `x` is the limit of a strictly
increasing sequence of points below it. -/
theorem exists_strictMono_tendsto_of_not_isOpen_singleton {x : X}
    (hx : ¬IsOpen ({x} : Set X)) :
    ∃ u : ℕ → X, StrictMono u ∧ (∀ n, u n < x) ∧ ∃ w ≤ x, Tendsto u atTop (𝓝 w) := by
  have hne : (Iio x).Nonempty := by
    by_contra h
    exact hx (isOpen_singleton_of_wellFoundedLT fun h' ↦ absurd h' h)
  have hnext : ∀ y < x, ∃ z, y < z ∧ z < x := by
    intro y hy
    by_contra hc
    push Not at hc
    refine hx (isOpen_singleton_of_wellFoundedLT fun _ ↦ ⟨y, hy, ?_⟩)
    ext z
    simp only [mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt]
    exact hc z
  choose! nxt hnxt using hnext
  obtain ⟨y₀, hy₀⟩ := hne
  let u : ℕ → X := fun n ↦ nxt^[n] y₀
  have hu : ∀ n, u n < x := by
    intro n
    induction n with
    | zero => exact hy₀
    | succ n ih =>
      simp only [u, Function.iterate_succ_apply'] at ih ⊢
      exact (hnxt _ ih).2
  have hmono : StrictMono u := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    simp only [u, Function.iterate_succ_apply']
    exact (hnxt _ (hu n)).1
  obtain ⟨w, hw⟩ := exists_isLUB_of_wellFoundedLT (S := range u)
    ⟨x, by rintro _ ⟨n, rfl⟩; exact (hu n).le⟩
  refine ⟨u, hmono, hu, w, hw.2 (by rintro _ ⟨n, rfl⟩; exact (hu n).le), ?_⟩
  exact tendsto_atTop_isLUB hmono.monotone hw

end PiBase
