module

public import Mathlib
public import PiBase.Properties.GOSpace
public import PiBase.Properties.UltranormalSpace

/-!
# T000465: GO-space ∧ Totally disconnected ⇒ Ultranormal

Let `A`, `B` be disjoint closed sets. For `a ∈ A`, `gM B a` is the maximal order-convex set
containing `a` and missing `B`; similarly `gM A b`. Each nonempty "transition region"
`gM B a ∩ gM A b` is open, and total disconnectedness gives a clopen cut inside it. The points
on the `A`-side of all the transitions form an open set; the same holds for `B`, and together
with the points lying in no `gM` these sets partition `X`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

namespace T000465

variable {X : Type*} [LinearOrder X]

/-- The maximal order-convex set containing `a` and missing `B`. -/
def gM (B : Set X) (a : X) : Set X := {z | uIcc a z ∩ B = ∅}

/-- The side of the transition region between `a` and `b` containing `a`. -/
def gSide (Cut : Set X → Set X) (A B : Set X) (a b : X) : Set X :=
  if a < b then Cut (gM B a ∩ gM A b) else (Cut (gM B a ∩ gM A b))ᶜ

/-- Points on the `A`-side. -/
def gU (Cut : Set X → Set X) (A B : Set X) : Set X :=
  {z | ∃ a ∈ A, z ∈ gM B a ∧ ∀ b ∈ B, z ∈ gM A b → z ∈ gSide Cut A B a b}

/-- The specification of a choice of cuts. -/
def CutSpec [TopologicalSpace X] (Cut : Set X → Set X) : Prop :=
  ∀ T : Set X, IsOpen T → T.Nonempty → IsClopen (Cut T) ∧
    ∃ x ∈ T, ∃ y ∈ T, x ≤ y ∧ (∀ w < x, w ∈ Cut T) ∧ ∀ w, y < w → w ∉ Cut T

lemma notMem_of_mem_gM {B : Set X} {a z : X} (h : z ∈ gM B a) : z ∉ B := fun hz ↦
  (eq_empty_iff_forall_notMem.1 h) z ⟨right_mem_uIcc, hz⟩

lemma mem_gM_of_mem_uIcc {A : Set X} {b x z : X} (hx : x ∈ gM A b) (hz : z ∈ uIcc x b) :
    z ∈ gM A b :=
  eq_empty_of_subset (inter_subset_inter_left _
    (uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_comm]; exact hz))) hx

lemma mem_gM_trans {A : Set X} {b z w : X} (hz : z ∈ gM A b) (hw : uIcc z w ∩ A = ∅) :
    w ∈ gM A b := by
  refine eq_empty_of_subset ?_ (union_empty_iff.2 ⟨hz, hw⟩ : (uIcc b z ∩ A) ∪ (uIcc z w ∩ A) = ∅)
  rw [← union_inter_distrib_right]
  exact inter_subset_inter_left _ uIcc_subset_uIcc_union_uIcc

lemma gM_subset {A : Set X} {b b' z : X} (h : z ∈ gM A b) (h' : z ∈ gM A b') :
    gM A b ⊆ gM A b' := by
  intro w hw
  change uIcc b z ∩ A = ∅ at h
  change uIcc b w ∩ A = ∅ at hw
  refine mem_gM_trans h' (eq_empty_of_subset ?_ (union_empty_iff.2 ⟨h, hw⟩))
  rw [← union_inter_distrib_right, uIcc_comm b z]
  exact inter_subset_inter_left _ uIcc_subset_uIcc_union_uIcc

lemma gM_eq {A : Set X} {b b' z : X} (h : z ∈ gM A b) (h' : z ∈ gM A b') :
    gM A b = gM A b' :=
  (gM_subset h h').antisymm (gM_subset h' h)

lemma orient {A B : Set X} (hAB : Disjoint A B) {a b z : X} (ha : a ∈ A) (hb : b ∈ B)
    (hza : z ∈ gM B a) (hzb : z ∈ gM A b) : a < b ↔ a < z := by
  have h1 : b ∉ uIcc a z := fun h ↦ (eq_empty_iff_forall_notMem.1 hza) b ⟨h, hb⟩
  have h2 : a ∉ uIcc b z := fun h ↦ (eq_empty_iff_forall_notMem.1 hzb) a ⟨h, ha⟩
  have hab : a ≠ b := fun h ↦ hAB.notMem_of_mem_left ha (h ▸ hb)
  rw [mem_uIcc] at h1 h2
  constructor
  · intro h; by_contra h'; push Not at h'; exact h2 (Or.inr ⟨h', h.le⟩)
  · intro h; by_contra h'; push Not at h'
    exact h2 (Or.inl ⟨h', h.le⟩)

lemma gSide_eq_of_mem {Cut : Set X → Set X} {A B : Set X} (hAB : Disjoint A B) {a b b' z : X}
    (ha : a ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hza : z ∈ gM B a) (hzb : z ∈ gM A b)
    (hzb' : z ∈ gM A b') : gSide Cut A B a b = gSide Cut A B a b' := by
  have h3 : (a < b ↔ a < b') := (orient hAB ha hb hza hzb).trans (orient hAB ha hb' hza hzb').symm
  simp only [gSide, gM_eq hzb hzb', h3]

lemma gSide_swap {Cut : Set X → Set X} {A B : Set X} {a b : X} (hab : a ≠ b) :
    gSide Cut B A b a = (gSide Cut A B a b)ᶜ := by
  simp only [gSide, inter_comm (gM A b)]
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, h.not_gt]
  · simp [h, h.not_gt]

lemma order_aux {t t' b b' : X} (hb : b ∉ uIcc t t') (hb' : b' ∉ uIcc t t')
    (h : (t < b ↔ t' < b')) (hbt : b ≠ t) (hbt' : b' ≠ t') :
    t' ∈ uIcc t b ∨ t ∈ uIcc t' b' := by
  simp only [mem_uIcc] at *
  rcases le_total t t' with h1 | h1 <;> rcases lt_or_gt_of_ne hbt with h2 | h2
  · have h3 : b' < t' := lt_of_le_of_ne (not_lt.1 fun h3 ↦ h2.not_gt (h.2 h3)) hbt'
    have h4 : b' < t := not_le.1 fun h4 ↦ hb' (Or.inl ⟨h4, h3.le⟩)
    exact Or.inr (Or.inr ⟨h4.le, h1⟩)
  · have h5 : t' < b := not_le.1 fun h5 ↦ hb (Or.inl ⟨h2.le, h5⟩)
    exact Or.inl (Or.inl ⟨h1, h5.le⟩)
  · have h5 : b < t' := not_le.1 fun h5 ↦ hb (Or.inr ⟨h5, h2.le⟩)
    exact Or.inl (Or.inr ⟨h5.le, h1⟩)
  · have h3 : t' < b' := h.1 h2
    have h4 : t < b' := not_le.1 fun h4 ↦ hb' (Or.inr ⟨h3.le, h4⟩)
    exact Or.inr (Or.inl ⟨h1, h4.le⟩)

lemma orient2 {A B : Set X} (hAB : Disjoint A B) {a b z : X} (ha : a ∈ A) (hb : b ∈ B)
    (hza : z ∈ gM B a) (hzb : z ∈ gM A b) : a < b ↔ z < b := by
  have h1 : b ∉ uIcc a z := fun h ↦ (eq_empty_iff_forall_notMem.1 hza) b ⟨h, hb⟩
  have h2 : a ∉ uIcc b z := fun h ↦ (eq_empty_iff_forall_notMem.1 hzb) a ⟨h, ha⟩
  have hab : a ≠ b := fun h ↦ hAB.notMem_of_mem_left ha (h ▸ hb)
  rw [mem_uIcc] at h1 h2
  constructor
  · intro h; by_contra h'; push Not at h'; exact h1 (Or.inl ⟨h.le, h'⟩)
  · intro h; by_contra h'; push Not at h'
    exact h1 (Or.inr ⟨h.le, lt_of_le_of_ne h' (Ne.symm hab) |>.le⟩)

lemma mem_gM_self {B : Set X} {a : X} (ha : a ∉ B) : a ∈ gM B a := by
  change uIcc a a ∩ B = ∅
  rw [uIcc_self]; exact singleton_inter_eq_empty.2 ha

lemma mem_gM_comm {B : Set X} {a z : X} (h : z ∈ gM B a) : a ∈ gM B z := by
  change uIcc z a ∩ B = ∅; rw [uIcc_comm]; exact h

lemma gSide_eq_of_lt_iff {Cut : Set X → Set X} {A B : Set X} (hAB : Disjoint A B) {a b b' t t' : X}
    (ha : a ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (hbb' : (a < b ↔ a < b'))
    (ht : t ∈ gM B a ∩ gM A b) (ht' : t' ∈ gM B a ∩ gM A b') :
    gSide Cut A B a b = gSide Cut A B a b' := by
  have htt : t' ∈ gM B t := mem_gM_trans (mem_gM_comm ht.1) ht'.1
  have hb1 : b ∉ uIcc t t' := fun h ↦ (eq_empty_iff_forall_notMem.1 htt) b ⟨h, hb⟩
  have hb2 : b' ∉ uIcc t t' := fun h ↦ (eq_empty_iff_forall_notMem.1 htt) b' ⟨h, hb'⟩
  have hor : t < b ↔ t' < b' :=
    (orient2 hAB ha hb ht.1 ht.2).symm.trans (hbb'.trans (orient2 hAB ha hb' ht'.1 ht'.2))
  have hbt : b ≠ t := fun h ↦ notMem_of_mem_gM ht.1 (h ▸ hb)
  have hbt' : b' ≠ t' := fun h ↦ notMem_of_mem_gM ht'.1 (h ▸ hb')
  rcases order_aux hb1 hb2 hor hbt hbt' with h | h
  · exact gSide_eq_of_mem hAB ha hb hb' ht'.1 (mem_gM_of_mem_uIcc ht.2 h) ht'.2
  · exact gSide_eq_of_mem hAB ha hb hb' ht.1 ht.2 (mem_gM_of_mem_uIcc ht'.2 h)

lemma subset_gU {Cut : Set X → Set X} {A B : Set X} (hAB : Disjoint A B) :
    A ⊆ gU Cut A B := fun a ha ↦
  ⟨a, ha, mem_gM_self (hAB.notMem_of_mem_left ha), fun _ _ hab ↦ absurd hab fun h ↦
    (eq_empty_iff_forall_notMem.1 h) a ⟨right_mem_uIcc, ha⟩⟩

section Top

variable [TopologicalSpace X]

lemma isOpen_gM (hGO : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id)
    {B : Set X} (hB : IsClosed B) (a : X) : IsOpen (gM B a) := by
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨N, ⟨hN, hNc⟩, hNB⟩ :=
    (hGO z).mem_iff.1 (hB.isOpen_compl.mem_nhds (notMem_of_mem_gM hz))
  refine mem_of_superset hN fun w hw ↦ mem_gM_trans hz ?_
  exact eq_empty_iff_forall_notMem.2 fun s hs ↦
    hNB (hNc.uIcc_subset (mem_of_mem_nhds hN) hw hs.1) hs.2

lemma isClopen_gSide {Cut : Set X → Set X} {A B : Set X} {a b : X}
    (h : IsClopen (Cut (gM B a ∩ gM A b))) : IsClopen (gSide Cut A B a b) := by
  unfold gSide; split_ifs
  · exact h
  · exact h.compl

lemma mem_gSide_of_notMem {Cut : Set X → Set X} (hcut : CutSpec Cut) {A B : Set X}
    (hAB : Disjoint A B) {a b z : X} (ha : a ∈ A) (hb : b ∈ B)
    (hT : IsOpen (gM B a ∩ gM A b)) (hne : (gM B a ∩ gM A b).Nonempty)
    (hz : z ∈ gM B a) (hzA : z ∉ gM A b) : z ∈ gSide Cut A B a b := by
  obtain ⟨-, x, hx, y, hy, -, hL, hR⟩ := hcut _ hT hne
  have h1 : b ∉ uIcc a z := fun h ↦ (eq_empty_iff_forall_notMem.1 hz) b ⟨h, hb⟩
  have hab : a ≠ b := fun h ↦ hAB.notMem_of_mem_left ha (h ▸ hb)
  rw [mem_uIcc] at h1
  unfold gSide
  split_ifs with h
  · have hzb : z < b := not_le.1 fun h' ↦ h1 (Or.inl ⟨h.le, h'⟩)
    exact hL z (not_le.1 fun hxz ↦ hzA (mem_gM_of_mem_uIcc hx.2 (mem_uIcc_of_le hxz hzb.le)))
  · have hba : b < a := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hab)
    have hbz : b < z := not_le.1 fun h' ↦ h1 (Or.inr ⟨h', hba.le⟩)
    exact hR z (not_le.1 fun hzy ↦ hzA (mem_gM_of_mem_uIcc hy.2 (mem_uIcc_of_ge hbz.le hzy)))

lemma isOpen_gU (hGO : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id)
    {Cut : Set X → Set X} (hcut : CutSpec Cut) {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) : IsOpen (gU Cut A B) := by
  classical
  refine isOpen_iff_mem_nhds.2 ?_
  rintro z ⟨a, ha, hza, hzS⟩
  have hT : ∀ b, IsOpen (gM B a ∩ gM A b) := fun b ↦
    (isOpen_gM hGO hB a).inter (isOpen_gM hGO hA b)
  have hz : ∀ b ∈ B, (gM B a ∩ gM A b).Nonempty → z ∈ gSide Cut A B a b := by
    intro b hb hne
    by_cases hzb : z ∈ gM A b
    · exact hzS b hb hzb
    · exact mem_gSide_of_notMem hcut hAB ha hb (hT b) hne hza hzb
  have key : ∀ p : Prop, ∃ S : Set X, IsOpen S ∧ z ∈ S ∧ ∀ b ∈ B, (a < b ↔ p) →
      ∀ w ∈ S, w ∈ gM B a → w ∈ gM A b → w ∈ gSide Cut A B a b := by
    intro p
    by_cases hP : ∃ b ∈ B, (a < b ↔ p) ∧ (gM B a ∩ gM A b).Nonempty
    · obtain ⟨b₀, hb₀, hp₀, hne₀⟩ := hP
      refine ⟨gSide Cut A B a b₀,
        (isClopen_gSide (hcut _ (hT b₀) hne₀).1).isOpen, hz b₀ hb₀ hne₀, ?_⟩
      intro b hb hp w hw hwa hwb
      rw [gSide_eq_of_lt_iff hAB ha hb hb₀ (hp.trans hp₀.symm) ⟨hwa, hwb⟩ hne₀.some_mem]
      exact hw
    · refine ⟨univ, isOpen_univ, trivial, fun b hb hp w _ hwa hwb ↦ ?_⟩
      exact absurd ⟨b, hb, hp, w, hwa, hwb⟩ hP
  obtain ⟨Su, hSuo, hzu, hSu⟩ := key True
  obtain ⟨Sd, hSdo, hzd, hSd⟩ := key False
  refine mem_of_superset ((((isOpen_gM hGO hB a).inter hSuo).inter hSdo).mem_nhds
    ⟨⟨hza, hzu⟩, hzd⟩) ?_
  rintro w ⟨⟨hwa, hwu⟩, hwd⟩
  refine ⟨a, ha, hwa, fun b hb hwb ↦ ?_⟩
  by_cases hab : a < b
  · exact hSu b hb (iff_true_intro hab) w hwu hwa hwb
  · exact hSd b hb (iff_false_intro hab) w hwd hwa hwb

lemma cut_aux (hGO : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id)
    (hIoi : ∀ d : X, IsOpen (Ioi d)) (hIio : ∀ d : X, IsOpen (Iio d))
    {x y : X} {u v : Set X} (hu : IsOpen u) (hv : IsOpen v) (hxy : x ≤ y)
    (hsub : Icc x y ⊆ u ∪ v) (hxu : x ∈ u) (hw : (Icc x y ∩ v).Nonempty)
    (huv : Icc x y ∩ (u ∩ v) = ∅) :
    ∃ L : Set X, IsClopen L ∧ (∀ w < x, w ∈ L) ∧ ∀ w, y < w → w ∉ L := by
  set L : Set X := {z | z ≤ y ∧ Icc x z ⊆ u}
  have hL1 : ∀ w < x, w ∈ L := fun w hw ↦
    ⟨hw.le.trans hxy, by rw [Icc_eq_empty (not_le.2 hw)]; exact empty_subset _⟩
  have hL2 : ∀ w, y < w → w ∉ L := fun w hw h ↦ not_le.2 hw h.1
  have huv' : ∀ s ∈ Icc x y, s ∈ u → s ∈ v → False := fun s hs h1 h2 ↦
    (eq_empty_iff_forall_notMem.1 huv) s ⟨hs, h1, h2⟩
  refine ⟨L, ⟨?_, ?_⟩, hL1, hL2⟩
  · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
    rcases lt_or_ge y z with hyz | hzy
    · exact mem_of_superset ((hIoi y).mem_nhds hyz) fun w hw ↦ hL2 w hw
    obtain ⟨t, ht, htu⟩ := not_subset.1 fun h ↦ hz ⟨hzy, h⟩
    have htI : t ∈ Icc x y := ⟨ht.1, ht.2.trans hzy⟩
    have htv : t ∈ v := (hsub htI).resolve_left htu
    by_cases hzv : z ∈ v
    · obtain ⟨N, ⟨hN, hNc⟩, hNs⟩ := (hGO z).mem_iff.1 (hv.mem_nhds hzv)
      refine mem_of_superset hN fun w hwN hwL ↦ ?_
      rcases lt_or_ge w x with hwx | hxw
      · exact huv' x ⟨le_rfl, hxy⟩ hxu
          (hNs (hNc.out hwN (mem_of_mem_nhds hN) ⟨hwx.le, ht.1.trans ht.2⟩))
      · exact huv' w ⟨hxw, hwL.1⟩ (hwL.2 ⟨hxw, le_rfl⟩) (hNs hwN)
    · have htz : t < z := lt_of_le_of_ne ht.2 fun h ↦ hzv (h ▸ htv)
      exact mem_of_superset ((hIoi t).mem_nhds htz) fun w hw hwL ↦ htu (hwL.2 ⟨ht.1, hw.le⟩)
  · refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    rcases lt_or_ge z x with hzx | hxz
    · exact mem_of_superset ((hIio x).mem_nhds hzx) fun w hw ↦ hL1 w hw
    have hzu : z ∈ u := hz.2 ⟨hxz, le_rfl⟩
    have hzy : z < y := lt_of_le_of_ne hz.1 fun hzy ↦ by
      obtain ⟨s, hs, hsv⟩ := hw
      subst hzy
      exact huv' s hs (hz.2 hs) hsv
    obtain ⟨N, ⟨hN, hNc⟩, hNs⟩ :=
      (hGO z).mem_iff.1 (inter_mem (hu.mem_nhds hzu) ((hIio y).mem_nhds hzy))
    refine mem_of_superset hN fun w hwN ↦ ⟨(hNs hwN).2.le, fun s hs ↦ ?_⟩
    rcases le_total s z with hsz | hzs
    · exact hz.2 ⟨hs.1, hsz⟩
    · exact (hNs (hNc.out (mem_of_mem_nhds hN) hwN ⟨hzs, hs.2⟩)).1

lemma exists_cut [TotallyDisconnectedSpace X]
    (hGO : ∀ x : X, (𝓝 x).HasBasis (fun s ↦ s ∈ 𝓝 x ∧ s.OrdConnected) id)
    (hIoi : ∀ d : X, IsOpen (Ioi d)) (hIio : ∀ d : X, IsOpen (Iio d))
    (T : Set X) (hT : IsOpen T) (hne : T.Nonempty) :
    ∃ L : Set X, IsClopen L ∧ ∃ x ∈ T, ∃ y ∈ T, x ≤ y ∧ (∀ w < x, w ∈ L) ∧
      ∀ w, y < w → w ∉ L := by
  obtain ⟨x, hx⟩ := hne
  by_cases h : ∃ y ∈ T, y ≠ x
  · obtain ⟨y, hy, hyx⟩ := h
    wlog hlt : x < y generalizing x y
    · exact this y hy x hx hyx.symm (lt_of_le_of_ne (not_lt.1 hlt) hyx)
    have hnc : ¬IsPreconnected (Icc x y) := fun hc ↦ hlt.ne
      (TotallyDisconnectedSpace.isTotallyDisconnected_univ (Icc x y) (subset_univ _) hc
        ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩)
    simp only [IsPreconnected, not_forall, not_nonempty_iff_eq_empty] at hnc
    obtain ⟨u, v, hu, hv, hsub, hune, hvne, huv⟩ := hnc
    rcases hsub ⟨le_rfl, hlt.le⟩ with hxu | hxv
    · obtain ⟨L, hL, h1, h2⟩ := cut_aux hGO hIoi hIio hu hv hlt.le hsub hxu hvne huv
      exact ⟨L, hL, x, hx, y, hy, hlt.le, h1, h2⟩
    · obtain ⟨L, hL, h1, h2⟩ := cut_aux hGO hIoi hIio hv hu hlt.le
        (by rw [union_comm]; exact hsub) hxv hune (by rw [inter_comm v u]; exact huv)
      exact ⟨L, hL, x, hx, y, hy, hlt.le, h1, h2⟩
  · push Not at h
    have hTx : T = {x} := eq_singleton_iff_unique_mem.2 ⟨hx, h⟩
    refine ⟨Iio x, ⟨?_, hIio x⟩, x, hx, x, hx, le_rfl, fun w hw ↦ hw,
      fun w hw h' ↦ lt_asymm hw h'⟩
    rw [← isOpen_compl_iff, compl_Iio, ← insert_Ioi, insert_eq]
    exact (hTx ▸ hT).union (hIoi x)

end Top

end T000465

/-- GO-space ∧ Totally disconnected ⇒ Ultranormal -/
@[pibase topology T000465]
theorem ultranormalSpace_of_goSpace_of_totallyDisconnectedSpace (X : Type*) [TopologicalSpace X]
    [GOSpace X] [TotallyDisconnectedSpace X] :
    UltranormalSpace X := by
  classical
  obtain ⟨_, hb⟩ := GOSpace.exists_order (X := X)
  have hIoi : ∀ d : X, IsOpen (Ioi d) := fun d ↦ isOpen_iff_mem_nhds.2 fun y (hy : d < y) ↦ by
    obtain ⟨N, ⟨hN, hNc⟩, hNd⟩ := (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds hy.ne')
    refine mem_of_superset hN fun z hz ↦ ?_
    by_contra hzd
    exact hNd (hNc.out hz (mem_of_mem_nhds hN) ⟨not_lt.1 hzd, hy.le⟩) rfl
  have hIio : ∀ d : X, IsOpen (Iio d) := fun d ↦ isOpen_iff_mem_nhds.2 fun y (hy : y < d) ↦ by
    obtain ⟨N, ⟨hN, hNc⟩, hNd⟩ := (hb y).mem_iff.1 (isOpen_compl_singleton.mem_nhds hy.ne)
    refine mem_of_superset hN fun z hz ↦ ?_
    by_contra hzd
    exact hNd (hNc.out (mem_of_mem_nhds hN) hz ⟨hy.le, not_lt.1 hzd⟩) rfl
  obtain ⟨Cut, hcut⟩ : ∃ Cut : Set X → Set X, T000465.CutSpec Cut := by
    refine ⟨fun T ↦ if h : ∃ L : Set X, IsClopen L ∧ ∃ x ∈ T, ∃ y ∈ T, x ≤ y ∧
      (∀ w < x, w ∈ L) ∧ ∀ w, y < w → w ∉ L then h.choose else ∅, fun T hT hne ↦ ?_⟩
    have h := T000465.exists_cut hb hIoi hIio T hT hne
    dsimp only
    rw [dite_eq_left h]
    exact h.choose_spec
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  set R : Set X := {z | (∀ a ∈ A, z ∉ T000465.gM B a) ∧ ∀ b ∈ B, z ∉ T000465.gM A b}
  set U := T000465.gU Cut A B
  set V := T000465.gU Cut B A
  have hRo : IsOpen R := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
    have hzA : z ∉ A := fun h ↦ hz.1 z h (T000465.mem_gM_self (hAB.notMem_of_mem_left h))
    have hzB : z ∉ B := fun h ↦ hz.2 z h (T000465.mem_gM_self (hAB.notMem_of_mem_right h))
    obtain ⟨N, ⟨hN, hNc⟩, hNs⟩ := (hb z).mem_iff.1
      ((hA.union hB).isOpen_compl.mem_nhds (by simp [hzA, hzB]))
    refine mem_of_superset hN fun w hw ↦
      ⟨fun a ha hwa ↦ hz.1 a ha ?_, fun b hb' hwb ↦ hz.2 b hb' ?_⟩
    · refine T000465.mem_gM_trans hwa (eq_empty_iff_forall_notMem.2 fun s hs ↦ ?_)
      exact hNs (hNc.uIcc_subset hw (mem_of_mem_nhds hN) hs.1) (Or.inr hs.2)
    · refine T000465.mem_gM_trans hwb (eq_empty_iff_forall_notMem.2 fun s hs ↦ ?_)
      exact hNs (hNc.uIcc_subset hw (mem_of_mem_nhds hN) hs.1) (Or.inl hs.2)
  have hUo : IsOpen U := T000465.isOpen_gU hb hcut hA hB hAB
  have hVo : IsOpen V := T000465.isOpen_gU hb hcut hB hA hAB.symm
  have hdisj : Disjoint (U ∪ R) V := by
    refine Set.disjoint_left.2 fun z hz ⟨b, hbB, hzb, hzS'⟩ ↦ ?_
    rcases hz with ⟨a, ha, hza, hzS⟩ | hz
    · have hab : a ≠ b := fun h ↦ hAB.notMem_of_mem_left ha (h ▸ hbB)
      have h1 := hzS' a ha hza
      rw [T000465.gSide_swap hab] at h1
      exact h1 (hzS b hbB hzb)
    · exact hz.2 b hbB hzb
  have hcov : ∀ z, z ∈ U ∪ R ∨ z ∈ V := by
    intro z
    by_cases h1 : ∃ a ∈ A, z ∈ T000465.gM B a
    · obtain ⟨a, ha, hza⟩ := h1
      by_cases h2 : ∃ b ∈ B, z ∈ T000465.gM A b
      · obtain ⟨b, hbB, hzb⟩ := h2
        by_cases hs : z ∈ T000465.gSide Cut A B a b
        · refine Or.inl (Or.inl ⟨a, ha, hza, fun b' hb' hzb' ↦ ?_⟩)
          rwa [← T000465.gSide_eq_of_mem hAB ha hbB hb' hza hzb hzb']
        · refine Or.inr ⟨b, hbB, hzb, fun a' ha' hza' ↦ ?_⟩
          have hab : a ≠ b := fun h ↦ hAB.notMem_of_mem_left ha (h ▸ hbB)
          rw [T000465.gSide_eq_of_mem hAB.symm hbB ha' ha hzb hza' hza,
            T000465.gSide_swap hab]
          exact hs
      · push Not at h2
        exact Or.inl (Or.inl ⟨a, ha, hza, fun b hb hzb ↦ absurd hzb (h2 b hb)⟩)
    · push Not at h1
      by_cases h2 : ∃ b ∈ B, z ∈ T000465.gM A b
      · obtain ⟨b, hbB, hzb⟩ := h2
        exact Or.inr ⟨b, hbB, hzb, fun a ha hza ↦ absurd hza (h1 a ha)⟩
      · push Not at h2
        exact Or.inl (Or.inr ⟨h1, h2⟩)
  have hUc : (U ∪ R)ᶜ = V := by
    ext z
    refine ⟨fun h ↦ (hcov z).resolve_left h, fun h h' ↦ Set.disjoint_left.1 hdisj h' h⟩
  have hVc : Vᶜ = U ∪ R := by rw [← hUc, compl_compl]
  refine ⟨U ∪ R, V, ⟨?_, hUo.union hRo⟩, ⟨?_, hVo⟩,
    (T000465.subset_gU hAB).trans subset_union_left, T000465.subset_gU hAB.symm, hdisj⟩
  · rw [← isOpen_compl_iff, hUc]; exact hVo
  · rw [← isOpen_compl_iff, hVc]; exact hUo.union hRo

end PiBase
