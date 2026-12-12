module

public import Mathlib
public import PiBase.Properties.GOSpace
public import PiBase.Properties.HereditarilySeparableSpace

/-!
# T000294: GO-space ∧ Separable ⇒ Hereditarily separable

Direct proof. Let `D` be countable dense. For `a < b` in `D` pick a point of `S ∩ (a, b)`; let
`C₁` be the set of these points. Every point of `S` outside `closure C₁` is isolated in `S`, and
the isolated points of `S` form a countable set: send `x` to `(d, compare x d)` where `d ∈ D`
lies in a convex open `U ∋ x` with `U ∩ S = {x}`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

private lemma separableSpace_of_goBasis {X : Type*} [TopologicalSpace X] [T2Space X]
    [LinearOrder X] [SeparableSpace X]
    (hb : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id) (S : Set X) :
    SeparableSpace S := by
  classical
  have hIoi : ∀ x : X, IsOpen (Ioi x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨s, ⟨hs, hsc⟩, hsx⟩ :=
      (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds (ne_of_gt hy))
    refine mem_of_superset hs fun z hz ↦ ?_
    by_contra h
    exact hsx (hsc.out hz (mem_of_mem_nhds hs) ⟨not_lt.1 h, le_of_lt hy⟩) rfl
  have hIio : ∀ x : X, IsOpen (Iio x) := by
    intro x
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨s, ⟨hs, hsc⟩, hsx⟩ :=
      (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds (ne_of_lt hy))
    refine mem_of_superset hs fun z hz ↦ ?_
    by_contra h
    exact hsx (hsc.out (mem_of_mem_nhds hs) hz ⟨le_of_lt hy, not_lt.1 h⟩) rfl
  have hIoo : ∀ a b : X, IsOpen (Ioo a b) := fun a b ↦ by
    rw [← Ioi_inter_Iio]; exact (hIoi a).inter (hIio b)
  have hbasis : ∀ x : X, ∀ s ∈ 𝓝 x, ∃ U, IsOpen U ∧ U.OrdConnected ∧ x ∈ U ∧ U ⊆ s := by
    intro x s hs
    obtain ⟨t, ⟨ht, htc⟩, hts⟩ := (hb x).mem_iff.1 hs
    refine ⟨interior t, isOpen_interior, ⟨fun a ha b hb' y hy ↦ ?_⟩,
      mem_interior_iff_mem_nhds.2 ht, interior_subset.trans hts⟩
    rcases hy.1.eq_or_lt with rfl | h1
    · exact ha
    rcases hy.2.eq_or_lt with rfl | h2
    · exact hb'
    exact interior_maximal ((Ioo_subset_Icc_self).trans
      (htc.out (interior_subset ha) (interior_subset hb'))) (hIoo a b) ⟨h1, h2⟩
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  -- the points `p (a, b) ∈ S ∩ (a, b)`
  let p : X × X → Set X := fun ab ↦
    if h : (S ∩ Ioo ab.1 ab.2).Nonempty then {h.some} else ∅
  have hpS : ∀ ab, p ab ⊆ S ∩ Ioo ab.1 ab.2 := by
    intro ab
    simp only [p]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  let C₁ := ⋃ ab ∈ D ×ˢ D, p ab
  have hC₁c : C₁.Countable := (hDc.prod hDc).biUnion fun ab _ ↦ by
    simp only [p]
    split_ifs
    · exact countable_singleton _
    · exact countable_empty
  have hC₁S : C₁ ⊆ S := iUnion₂_subset fun ab _ ↦ (hpS ab).trans inter_subset_left
  have hp : ∀ a ∈ D, ∀ b ∈ D, (S ∩ Ioo a b).Nonempty → ∃ c ∈ C₁, c ∈ Ioo a b := by
    intro a ha b hb' h
    refine ⟨h.some, mem_biUnion (x := (a, b)) ⟨ha, hb'⟩ ?_, h.some_mem.2⟩
    simp only [p, dite_eq_left h, mem_singleton_iff]
  -- isolated points of `S`
  let Iso := {x ∈ S | ∃ V, IsOpen V ∧ V ∩ S = {x}}
  have hIso : Iso.Countable := by
    have : ∀ x ∈ Iso, ∃ d, d ∈ D ∧ ∃ U, U.OrdConnected ∧ x ∈ U ∧ U ∩ S = {x} ∧ d ∈ U := by
      rintro x ⟨hxS, V, hV, hVS⟩
      obtain ⟨U, hU, hUc, hxU, hUV⟩ := hbasis x V (hV.mem_nhds (hVS.symm.subset rfl).1)
      obtain ⟨d, hdD, hdU⟩ := hDd.exists_mem_open hU ⟨x, hxU⟩
      refine ⟨d, hdD, U, hUc, hxU, ?_, hdU⟩
      refine Subset.antisymm (fun z hz ↦ ?_) (singleton_subset_iff.2 ⟨hxU, hxS⟩)
      rw [← hVS]
      exact ⟨hUV hz.1, hz.2⟩
    choose! d hd U hUc hxU hUS hdU using this
    have key : ∀ x ∈ Iso, ∀ y ∈ Iso, d x = d y → compare x (d x) = compare y (d y) →
        x < y → False := by
      intro x hx y hy hd' hc hxy
      have hyS : y ∈ S := hy.1
      have hxS : x ∈ S := hx.1
      rcases lt_trichotomy x (d x) with h | h | h
      · rw [compare_lt_iff_lt.2 h, eq_comm, compare_lt_iff_lt, ← hd'] at hc
        have : y ∈ U x ∩ S := ⟨(hUc x hx).out (hxU x hx) (hdU x hx) ⟨hxy.le, hc.le⟩, hyS⟩
        rw [hUS x hx] at this
        exact hxy.ne' this
      · rw [compare_eq_iff_eq.2 h, eq_comm, compare_eq_iff_eq, ← hd', ← h] at hc
        exact hxy.ne' hc
      · rw [compare_gt_iff_gt.2 h, eq_comm, compare_gt_iff_gt, ← hd'] at hc
        have : x ∈ U y ∩ S :=
          ⟨(hUc y hy).out (hdU y hy) (hxU y hy) ⟨(hd' ▸ h).le, hxy.le⟩, hxS⟩
        rw [hUS y hy] at this
        exact hxy.ne this
    refine MapsTo.countable_of_injOn (f := fun x ↦ (d x, compare x (d x)))
      (t := D ×ˢ univ) (fun x hx ↦ ⟨hd x hx, trivial⟩) ?_ (hDc.prod countable_univ)
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    rcases lt_trichotomy x y with h | h | h
    · exact (key x hx y hy hxy.1 hxy.2 h).elim
    · exact h
    · exact (key y hy x hx hxy.1.symm hxy.2.symm h).elim
  -- points of `S` away from `C₁` are isolated
  have hB : ∀ x ∈ S, x ∉ closure C₁ → x ∈ Iso := by
    intro x hxS hx
    rw [mem_closure_iff_nhds] at hx
    push Not at hx
    obtain ⟨s, hs, hsC⟩ := hx
    obtain ⟨U, hU, hUc, hxU, hUs⟩ := hbasis x s hs
    have hUC : ∀ c ∈ C₁, c ∉ U := fun c hc hcU ↦
      (not_nonempty_iff_eq_empty.2 hsC) ⟨c, hUs hcU, hc⟩
    obtain ⟨R, hRo, hxR, hR⟩ : ∃ R, IsOpen R ∧ x ∈ R ∧
        ∀ y ∈ R, ∀ d₁ ∈ D, d₁ ∈ U → x < d₁ → ∃ d ∈ D, d ∈ U ∧ y < d := by
      by_cases h : ∃ d ∈ D, d ∈ U ∧ x < d
      · obtain ⟨d, hdD, hdU, hxd⟩ := h
        exact ⟨Iio d, hIio d, hxd, fun y hy _ _ _ _ ↦ ⟨d, hdD, hdU, hy⟩⟩
      · push Not at h
        exact ⟨univ, isOpen_univ, trivial, fun y _ d₁ hd₁ hd₁U hxd₁ ↦
          absurd (h d₁ hd₁ hd₁U) (not_le.2 hxd₁)⟩
    obtain ⟨L, hLo, hxL, hL⟩ : ∃ L, IsOpen L ∧ x ∈ L ∧
        ∀ y ∈ L, ∀ d₁ ∈ D, d₁ ∈ U → d₁ < x → ∃ d ∈ D, d ∈ U ∧ d < y := by
      by_cases h : ∃ d ∈ D, d ∈ U ∧ d < x
      · obtain ⟨d, hdD, hdU, hxd⟩ := h
        exact ⟨Ioi d, hIoi d, hxd, fun y hy _ _ _ _ ↦ ⟨d, hdD, hdU, hy⟩⟩
      · push Not at h
        exact ⟨univ, isOpen_univ, trivial, fun y _ d₁ hd₁ hd₁U hxd₁ ↦
          absurd (h d₁ hd₁ hd₁U) (not_le.2 hxd₁)⟩
    set U' := U ∩ R ∩ L
    have hU' : IsOpen U' := (hU.inter hRo).inter hLo
    have hright : ∀ y ∈ S ∩ U', x < y → Ioo x y = ∅ := by
      rintro y ⟨hyS, ⟨hyU, hyR⟩, -⟩ hxy
      by_contra hne
      obtain ⟨d₁, hd₁D, hd₁⟩ := hDd.exists_mem_open (hIoo x y) (ne_empty_iff_nonempty.1 hne)
      have hd₁U : d₁ ∈ U := hUc.out hxU hyU ⟨hd₁.1.le, hd₁.2.le⟩
      obtain ⟨d, hdD, hdU, hyd⟩ := hR y hyR d₁ hd₁D hd₁U hd₁.1
      obtain ⟨c, hcC, hc⟩ := hp d₁ hd₁D d hdD ⟨y, hyS, hd₁.2, hyd⟩
      exact hUC c hcC (hUc.out hd₁U hdU ⟨hc.1.le, hc.2.le⟩)
    have hleft : ∀ y ∈ S ∩ U', y < x → Ioo y x = ∅ := by
      rintro y ⟨hyS, ⟨hyU, -⟩, hyL⟩ hxy
      by_contra hne
      obtain ⟨d₁, hd₁D, hd₁⟩ := hDd.exists_mem_open (hIoo y x) (ne_empty_iff_nonempty.1 hne)
      have hd₁U : d₁ ∈ U := hUc.out hyU hxU ⟨hd₁.1.le, hd₁.2.le⟩
      obtain ⟨d, hdD, hdU, hyd⟩ := hL y hyL d₁ hd₁D hd₁U hd₁.2
      obtain ⟨c, hcC, hc⟩ := hp d hdD d₁ hd₁D ⟨y, hyS, hyd, hd₁.1⟩
      exact hUC c hcC (hUc.out hdU hd₁U ⟨hc.1.le, hc.2.le⟩)
    have hA : {y | x < y ∧ Ioo x y = ∅}.Subsingleton := by
      intro y₁ h₁ y₂ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : y₁ ∈ Ioo x y₂ := ⟨h₁.1, h⟩
        rw [h₂.2] at this; exact this
      · have : y₂ ∈ Ioo x y₁ := ⟨h₂.1, h⟩
        rw [h₁.2] at this; exact this
    have hA' : {y | y < x ∧ Ioo y x = ∅}.Subsingleton := by
      intro y₁ h₁ y₂ h₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : y₂ ∈ Ioo y₁ x := ⟨h, h₂.1⟩
        rw [h₁.2] at this; exact this
      · have : y₁ ∈ Ioo y₂ x := ⟨h, h₁.1⟩
        rw [h₂.2] at this; exact this
    have hF : (S ∩ U').Finite := by
      refine (((finite_singleton x).union hA.finite).union hA'.finite).subset ?_
      intro y hy
      rcases lt_trichotomy x y with h | rfl | h
      · exact Or.inl (Or.inr ⟨h, hright y hy h⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨h, hleft y hy h⟩
    refine ⟨hxS, U' \ ((S ∩ U') \ {x}), hU'.sdiff (hF.sdiff).isClosed, ?_⟩
    ext z
    simp only [mem_inter_iff, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hzU, hz⟩, hzS⟩
      by_contra hzx
      exact hz ⟨⟨hzS, hzU⟩, hzx⟩
    · rintro rfl
      exact ⟨⟨⟨⟨hxU, hxR⟩, hxL⟩, fun h ↦ h.2 rfl⟩, hxS⟩
  refine ⟨⟨Subtype.val ⁻¹' (C₁ ∪ Iso), (hC₁c.union hIso).preimage Subtype.val_injective, ?_⟩⟩
  rw [Subtype.dense_iff, Subtype.image_preimage_coe,
    inter_eq_right.2 (union_subset hC₁S fun x (hx : x ∈ Iso) ↦ hx.1)]
  intro x hx
  by_cases h : x ∈ closure C₁
  · exact closure_mono subset_union_left h
  · exact subset_closure (Or.inr (hB x hx h))

/-- GO-space ∧ Separable ⇒ Hereditarily separable -/
@[pibase topology T000294]
theorem hereditarilySeparableSpace_of_goSpace_of_separableSpace (X : Type*) [TopologicalSpace X]
    [GOSpace X] [TopologicalSpace.SeparableSpace X] :
    HereditarilySeparableSpace X := by
  obtain ⟨_, hb⟩ := GOSpace.exists_order (X := X)
  exact ⟨separableSpace_of_goBasis hb⟩

end PiBase
