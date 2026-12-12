module

public import Mathlib
public import PiBase.Lemmas.Ordinal
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.OrdinalSpace

/-!
# T000495: Ordinal space ∧ $G_\delta$ space ⇒ Countable

Let `S` be the set of points with countably many predecessors and `F` the (closed) set of
non-isolated points. If `U ⊇ F` is open, then `S \ U` is countable: otherwise it contains a
strictly increasing sequence whose supremum lies in `S ∩ F \ U`. Hence `S \ F` is countable if `F`
is a $G_δ$ set. But if `X` is uncountable then so is `S`, and the successor map embeds `S`
into `S \ F`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ordinal space ∧ $G_\delta$ space ⇒ Countable -/
@[pibase topology T000495]
theorem countable_of_ordinalSpace_of_gDeltaSpace (X : Type*) [TopologicalSpace X] [OrdinalSpace X]
    [GDeltaSpace X] :
    Countable X := by
  obtain ⟨lo, hwf, hot⟩ := OrdinalSpace.exists_order (X := X)
  by_contra hX
  rw [← countable_univ_iff] at hX
  set S : Set X := {x | (Iio x).Countable} with hSdef
  set F : Set X := {x | ¬IsOpen ({x} : Set X)} with hFdef
  have hIic : ∀ x ∈ S, (Iic x).Countable := fun x hx ↦ by
    rw [← insert_Iio]; exact hx.insert x
  -- `S` is uncountable
  have hSu : ¬S.Countable := by
    intro hS
    have hne : Sᶜ.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
      exact hX (h ▸ hS)
    obtain ⟨c, hc, hmin⟩ := wellFounded_lt.has_min _ hne
    refine hc (hS.mono fun y hy ↦ ?_)
    by_contra hyS
    exact hmin y hyS hy
  -- `F` is closed
  have hF : IsClosed F := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨{x}, ?_, not_not.mp hx, rfl⟩
    rintro y rfl
    exact hx
  -- Key claim
  have key : ∀ U, IsOpen U → F ⊆ U → (S \ U).Countable := by
    intro U hU hFU
    by_contra hSU
    have hnext : ∀ s ∈ S, ∃ z ∈ S \ U, s < z := by
      intro s hs
      by_contra h
      push Not at h
      exact hSU ((hIic s hs).mono fun z hz ↦ h z hz)
    have hne : (S \ U).Nonempty := by
      by_contra h
      exact hSU (not_nonempty_iff_eq_empty.mp h ▸ countable_empty)
    choose! nxt hnxtSU hnxt using hnext
    obtain ⟨z₀, hz₀⟩ := hne
    let u : ℕ → X := fun n ↦ nxt^[n] z₀
    have hu : ∀ n, u n ∈ S \ U := by
      intro n
      induction n with
      | zero => exact hz₀
      | succ n ih =>
        simp only [u, Function.iterate_succ_apply'] at ih ⊢
        exact hnxtSU _ ih.1
    have hmono : StrictMono u := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      simp only [u, Function.iterate_succ_apply']
      exact hnxt _ (hu n).1
    have hcU : (⋃ n, Iic (u n)).Countable := countable_iUnion fun n ↦ hIic _ (hu n).1
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ⋃ n, Iic (u n) := by
      by_contra h
      push Not at h
      exact hX (hcU.mono fun x _ ↦ h x)
    have hbdd : BddAbove (range u) := by
      refine ⟨c, ?_⟩
      rintro _ ⟨n, rfl⟩
      by_contra h
      exact hc (mem_iUnion.mpr ⟨n, (not_le.mp h).le⟩)
    obtain ⟨w, hw⟩ := exists_isLUB_of_wellFoundedLT hbdd
    have hlim : Tendsto u atTop (𝓝 w) := tendsto_atTop_isLUB hmono.monotone hw
    have hlt : ∀ n, u n < w := fun n ↦
      (hmono (Nat.lt_succ_self n)).trans_le (hw.1 ⟨n + 1, rfl⟩)
    have hwS : w ∈ S := by
      refine hcU.mono fun y hy ↦ ?_
      by_contra h
      simp only [mem_iUnion, mem_Iic, not_exists, not_le] at h
      exact (not_le.mpr hy) (hw.2 (by rintro _ ⟨n, rfl⟩; exact (h n).le))
    have hwF : w ∈ F := by
      intro ho
      obtain ⟨n, hn⟩ := (hlim.eventually (ho.mem_nhds rfl)).exists
      exact (hlt n).ne hn
    have hwU : w ∉ U :=
      hU.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).2)
    exact hwU (hFU hwF)
  -- Hence `S \ F` is countable
  obtain ⟨T, hTo, hTc, hFT⟩ := GDeltaSpace.isGδ F hF
  have hSF : (S \ F).Countable := by
    refine Countable.mono ?_
      (hTc.biUnion fun U hU ↦ key U (hTo U hU) (hFT ▸ sInter_subset_of_mem hU))
    rintro x ⟨hxS, hxF⟩
    rw [hFT, mem_sInter] at hxF
    push Not at hxF
    obtain ⟨U, hU, hxU⟩ := hxF
    exact mem_biUnion hU ⟨hxS, hxU⟩
  -- The successor map embeds `S` into `S \ F`
  have hsucc : ∀ s ∈ S, ∃ t ∈ S \ F, s < t ∧ ∀ z, s < z → t ≤ z := by
    intro s hs
    have hne : (Ioi s).Nonempty := by
      by_contra h
      refine hSu ((hIic s hs).mono fun z _ ↦ ?_)
      by_contra hz
      exact h ⟨z, not_le.mp hz⟩
    obtain ⟨t, ht, hmin⟩ := wellFounded_lt.has_min _ hne
    have hle : ∀ z, s < z → t ≤ z := fun z hz ↦ not_lt.mp (hmin z hz)
    refine ⟨t, ⟨?_, ?_⟩, ht, hle⟩
    · obtain ⟨z, hzS, hz⟩ : ∃ z ∈ S, s < z := by
        by_contra h
        push Not at h
        exact hSu ((hIic s hs).mono fun z hz ↦ h z hz)
      exact hzS.mono (Iio_subset_Iio (hle z hz))
    · refine not_not.mpr (isOpen_singleton_of_wellFoundedLT fun _ ↦ ⟨s, ht, ?_⟩)
      ext z
      simp only [mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt]
      exact fun h ↦ hle z h
  choose! g hgSF hgs hgle using hsucc
  refine hSu (MapsTo.countable_of_injOn (f := g) (fun s hs ↦ hgSF s hs) ?_ hSF)
  intro a ha b hb hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hgs b hb).not_ge (hab ▸ hgle a ha b h)
  · exact (hgs a ha).not_ge (hab ▸ hgle b hb a h)

end PiBase
