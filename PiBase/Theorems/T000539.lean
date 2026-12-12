module

public import Mathlib
public import PiBase.Properties.GOSpace

/-!
# T000539: GO-space ∧ Extremally disconnected ⇒ Discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In an extremally disconnected Hausdorff space with a linear order such that each point has
a base of order-convex neighborhoods, no point is a limit of points strictly below it. -/
private lemma extremallyDisconnected_aux {Y : Type*} [TopologicalSpace Y] [LinearOrder Y]
    [T2Space Y]
    [ExtremallyDisconnected Y]
    (hb : ∀ y : Y, (𝓝 y).HasBasis (fun s ↦ s ∈ 𝓝 y ∧ s.OrdConnected) id) (x : Y)
    (hx : ∀ N ∈ 𝓝 x, ∃ y ∈ N, y < x) : False := by
  have hIoi : ∀ a : Y, IsOpen (Ioi a) := fun a ↦ isOpen_iff_mem_nhds.2 fun y hy ↦ by
    obtain ⟨s, ⟨hs, hsc⟩, hsa⟩ := (hb y).mem_iff.1 (compl_singleton_mem_nhds (ne_of_gt hy))
    refine mem_of_superset hs fun c hc ↦ ?_
    by_contra hca
    exact hsa (hsc.out hc (mem_of_mem_nhds hs) ⟨not_lt.1 hca, le_of_lt hy⟩) rfl
  have hIio : ∀ a : Y, IsOpen (Iio a) := fun a ↦ isOpen_iff_mem_nhds.2 fun y hy ↦ by
    obtain ⟨s, ⟨hs, hsc⟩, hsa⟩ := (hb y).mem_iff.1 (compl_singleton_mem_nhds (ne_of_lt hy))
    refine mem_of_superset hs fun c hc ↦ ?_
    by_contra hca
    exact hsa (hsc.out (mem_of_mem_nhds hs) hc ⟨le_of_lt hy, not_lt.1 hca⟩) rfl
  have hgap : ∀ z, z < x → ∃ w, z < w ∧ w < x := fun z hz ↦ by
    obtain ⟨w, hw, hwx⟩ := hx _ ((hIoi z).mem_nhds hz)
    exact ⟨w, hw, hwx⟩
  have hcl : ∀ A : Set Y, (∀ z < x, ∃ a ∈ A, z < a ∧ a < x) → x ∈ closure A := by
    intro A hA
    refine mem_closure_iff_nhds.2 fun N hN ↦ ?_
    obtain ⟨s, ⟨hs, hsc⟩, hsN⟩ := (hb x).mem_iff.1 hN
    obtain ⟨z, hz, hzx⟩ := hx s hs
    obtain ⟨a, ha, hza, hax⟩ := hA z hzx
    exact ⟨a, hsN (hsc.out hz (mem_of_mem_nhds hs) ⟨hza.le, hax.le⟩), ha⟩
  let Good : Set Y × Set Y → Prop := fun p ↦ IsOpen p.1 ∧ IsOpen p.2 ∧ Disjoint p.1 p.2 ∧
    p.1 ⊆ Iio x ∧ p.2 ⊆ Iio x ∧ (∀ a ∈ p.1, ∃ b ∈ p.2, a < b) ∧ (∀ b ∈ p.2, ∃ a ∈ p.1, b < a)
  obtain ⟨m, hm⟩ := zorn_le₀ {p | Good p} fun c hcS hc ↦ by
    refine ⟨(⋃ q ∈ c, q.1, ⋃ q ∈ c, q.2), ⟨isOpen_biUnion fun q hq ↦ (hcS hq).1,
      isOpen_biUnion fun q hq ↦ (hcS hq).2.1, ?_, ?_, ?_, ?_, ?_⟩, fun q hq ↦
      ⟨subset_biUnion_of_mem (u := fun q : Set Y × Set Y ↦ q.1) hq,
        subset_biUnion_of_mem (u := fun q : Set Y × Set Y ↦ q.2) hq⟩⟩
    · refine disjoint_left.2 fun a ha ha' ↦ ?_
      obtain ⟨q₁, hq₁, ha₁⟩ := mem_iUnion₂.1 ha
      obtain ⟨q₂, hq₂, ha₂⟩ := mem_iUnion₂.1 ha'
      rcases hc.total hq₁ hq₂ with h | h
      · exact disjoint_left.1 (hcS hq₂).2.2.1 (h.1 ha₁) ha₂
      · exact disjoint_left.1 (hcS hq₁).2.2.1 ha₁ (h.2 ha₂)
    · exact iUnion₂_subset fun q hq ↦ (hcS hq).2.2.2.1
    · exact iUnion₂_subset fun q hq ↦ (hcS hq).2.2.2.2.1
    · intro a ha
      obtain ⟨q, hq, haq⟩ := mem_iUnion₂.1 ha
      obtain ⟨b, hb, hab⟩ := (hcS hq).2.2.2.2.2.1 a haq
      exact ⟨b, mem_iUnion₂.2 ⟨q, hq, hb⟩, hab⟩
    · intro b hb
      obtain ⟨q, hq, hbq⟩ := mem_iUnion₂.1 hb
      obtain ⟨a, ha, hba⟩ := (hcS hq).2.2.2.2.2.2 b hbq
      exact ⟨a, mem_iUnion₂.2 ⟨q, hq, ha⟩, hba⟩
  obtain ⟨hmo1, hmo2, hmd, hm1x, hm2x, hm12, hm21⟩ := hm.prop
  have hcof : ∀ z < x, ∃ a ∈ m.1, z < a := by
    intro z hz
    by_contra! hle
    have hle2 : ∀ b ∈ m.2, b < z := fun b hb ↦ by
      obtain ⟨a, ha, hba⟩ := hm21 b hb
      exact hba.trans_le (hle a ha)
    classical
    choose g hg using hgap
    let G : Y → Y := fun y ↦ if h : y < x then g y h else y
    let t : ℕ → Y := fun n ↦ G^[n + 1] z
    have ht : ∀ n, z < t n ∧ t n < x ∧ t n < t (n + 1) := by
      have key : ∀ y, y < x → y < G y ∧ G y < x := fun y hy ↦ by
        simp only [G, hy, ↓reduceDIte]; exact hg y hy
      intro n
      induction n with
      | zero =>
        have h0 : t 0 = G z := rfl
        have h1 : t 1 = G (t 0) := Function.iterate_succ_apply' G 1 z
        rw [h1, h0]
        exact ⟨(key z hz).1, (key z hz).2, (key _ (key z hz).2).1⟩
      | succ n ih =>
        have h1 : t (n + 1) = G (t n) := Function.iterate_succ_apply' G (n + 1) z
        have h2 : t (n + 2) = G (t (n + 1)) := Function.iterate_succ_apply' G (n + 2) z
        have k1 := key _ ih.2.1
        rw [← h1] at k1
        have k2 := key _ k1.2
        rw [← h2] at k2
        exact ⟨ih.1.trans ih.2.2, k1.2, k2.1⟩
    have hmono : StrictMono t := strictMono_nat_of_lt_succ fun n ↦ (ht n).2.2
    let A' := m.1 ∪ ⋃ k, Ioo (t (4 * k)) (t (4 * k + 2))
    let B' := m.2 ∪ ⋃ k, Ioo (t (4 * k + 2)) (t (4 * k + 4))
    have hgood : Good (A', B') := by
      refine ⟨hmo1.union (isOpen_iUnion fun k ↦ (hIoi _).inter (hIio _)),
        hmo2.union (isOpen_iUnion fun k ↦ (hIoi _).inter (hIio _)), ?_, ?_, ?_, ?_, ?_⟩
      · refine disjoint_left.2 fun a ha ha' ↦ ?_
        rcases ha with ha | ha <;> rcases ha' with ha' | ha'
        · exact disjoint_left.1 hmd ha ha'
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha'
          exact absurd ((ht _).1.trans hk.1) (not_lt.2 (hle a ha))
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          exact absurd ((ht _).1.trans hk.1) (not_lt.2 (hle2 a ha').le)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          obtain ⟨j, hj⟩ := mem_iUnion.1 ha'
          rcases le_or_gt k j with hkj | hkj
          · exact lt_irrefl a ((hk.2.trans_le
              (hmono.monotone (show 4 * k + 2 ≤ 4 * j + 2 by omega))).trans hj.1)
          · exact lt_irrefl a ((hj.2.trans_le
              (hmono.monotone (show 4 * j + 4 ≤ 4 * k by omega))).trans hk.1)
      · rintro a (ha | ha)
        · exact hm1x ha
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          exact hk.2.trans (ht _).2.1
      · rintro a (ha | ha)
        · exact hm2x ha
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          exact hk.2.trans (ht _).2.1
      · rintro a (ha | ha)
        · obtain ⟨b, hb, hab⟩ := hm12 a ha
          exact ⟨b, .inl hb, hab⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 ha
          exact ⟨t (4 * k + 3), .inr (mem_iUnion.2 ⟨k, hmono (by omega), hmono (by omega)⟩),
            hk.2.trans (hmono (by omega))⟩
      · rintro b (hb | hb)
        · obtain ⟨a, ha, hba⟩ := hm21 b hb
          exact ⟨a, .inl ha, hba⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 hb
          refine ⟨t (4 * k + 5), .inr (mem_iUnion.2 ⟨k + 1, hmono (by omega),
            hmono (by omega)⟩), hk.2.trans (hmono (by omega))⟩
    have hle' : m ≤ (A', B') := ⟨subset_union_left, subset_union_left⟩
    have := (hm.2 hgood hle').1
    have h1 : t 1 ∈ m.1 := this (.inr (mem_iUnion.2 ⟨0, hmono (by omega), hmono (by omega)⟩))
    exact absurd (hle _ h1) (not_le.2 (ht 1).1)
  have hx1 : x ∈ closure m.1 := hcl _ fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := hcof z hz
    exact ⟨a, ha, hza, hm1x ha⟩
  have hx2 : x ∈ closure m.2 := hcl _ fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := hcof z hz
    obtain ⟨b, hb, hab⟩ := hm12 a ha
    exact ⟨b, hb, hza.trans hab, hm2x hb⟩
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hx2 _
    (ExtremallyDisconnected.open_closure _ hmo1) hx1
  exact disjoint_left.1 (hmd.closure_left hmo2) hy1 hy2

/-- GO-space ∧ Extremally disconnected ⇒ Discrete -/
@[pibase topology T000539]
theorem discreteTopology_of_goSpace_of_extremallyDisconnected (X : Type*) [TopologicalSpace X]
    [GOSpace X] [ExtremallyDisconnected X] :
    DiscreteTopology X := by
  obtain ⟨ord, hb⟩ := GOSpace.exists_order (X := X)
  refine discreteTopology_iff_singleton_mem_nhds.2 fun x ↦ ?_
  by_cases hl : ∀ N ∈ 𝓝 x, ∃ y ∈ N, y < x
  · exact (extremallyDisconnected_aux hb x hl).elim
  by_cases hr : ∀ N ∈ 𝓝 x, ∃ y ∈ N, x < y
  · have hb' : ∀ y : Xᵒᵈ, (𝓝 y).HasBasis (fun s ↦ s ∈ 𝓝 y ∧ s.OrdConnected) id := fun y ↦
      ⟨fun s ↦ ((hb (OrderDual.ofDual y)).mem_iff (t := s)).trans
        ⟨fun ⟨u, hu, hus⟩ ↦ ⟨u, ⟨hu.1, hu.2.dual⟩, hus⟩,
          fun ⟨u, hu, hus⟩ ↦ ⟨u, ⟨hu.1, hu.2.dual⟩, hus⟩⟩⟩
    have : T2Space Xᵒᵈ := (inferInstance : T2Space X)
    have : ExtremallyDisconnected Xᵒᵈ := ‹ExtremallyDisconnected X›
    exact (extremallyDisconnected_aux (Y := Xᵒᵈ) hb' (OrderDual.toDual x) hr).elim
  push Not at hl hr
  obtain ⟨N₁, hN₁, h₁⟩ := hl
  obtain ⟨N₂, hN₂, h₂⟩ := hr
  refine mem_of_superset (inter_mem hN₁ hN₂) fun y hy ↦ ?_
  exact le_antisymm (h₂ y hy.2) (h₁ y hy.1)

end PiBase
