module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.UltraparacompactSpace
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.LocallyFiniteSpace
public import PiBase.Properties.LocallyRelativelyCompactSpace
public import PiBase.Properties.WeaklyCountablyCompactSpace
public import PiBase.Spaces.HjalmarEkdal

/-!
# Traits of `HjalmarEkdal` (S000047)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.HjalmarEkdal

/-- The underlying natural number of a point. -/
def v (x : HjalmarEkdal) : ℕ := x.ofTopology

/-- The point of `HjalmarEkdal` with value `n`. -/
def mk (n : ℕ) : HjalmarEkdal := WithTopology.toTopology _ n

@[simp] lemma v_mk (n : ℕ) : v (mk n) = n := rfl

lemma v_injective : Function.Injective v := WithTopology.ofTopology_injective _

@[simp] lemma mk_inj {m n : ℕ} : mk m = mk n ↔ m = n := WithTopology.toTopology_inj _

@[simp] lemma mk_v (x : HjalmarEkdal) : mk (v x) = x := rfl

lemma generateOpen_succ {s : Set ℕ}
    (hs : GenerateOpen {S | ∃ n : ℕ, S = {x : ℕ | x = n ∨ (Even n ∧ x = n + 1)}} s) :
    ∀ n, Even n → n ∈ s → n + 1 ∈ s := by
  induction hs with
  | basic s hs =>
    obtain ⟨m, rfl⟩ := hs
    rintro n hn (rfl | ⟨hm, rfl⟩)
    · exact Or.inr ⟨hn, rfl⟩
    · simp only [Nat.even_iff] at hn hm; omega
  | univ => simp
  | inter s t _ _ hs ht => exact fun n hn h ↦ ⟨hs n hn h.1, ht n hn h.2⟩
  | sUnion S _ hS =>
    rintro n hn ⟨s, hsS, hns⟩
    exact ⟨s, hsS, hS s hsS n hn hns⟩

/-- The minimal open neighborhood of a point with value `n`. -/
def B (n : ℕ) : Set HjalmarEkdal := {z | v z = n ∨ (Even n ∧ v z = n + 1)}

/-- A set is open iff with every even point `n` it contains `n + 1`. -/
theorem isOpen_iff {U : Set HjalmarEkdal} :
    IsOpen U ↔ ∀ n, Even n → mk n ∈ U → mk (n + 1) ∈ U := by
  constructor
  · exact fun h ↦ generateOpen_succ ((WithTopology.isOpen_iff _).1 h)
  · intro h
    rw [WithTopology.isOpen_iff]
    have : WithTopology.toTopology _ ⁻¹' U =
        ⋃ n ∈ WithTopology.toTopology _ ⁻¹' U, {x : ℕ | x = n ∨ (Even n ∧ x = n + 1)} := by
      ext y
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun hy ↦ ⟨y, hy, Or.inl rfl⟩, ?_⟩
      rintro ⟨x, hx, rfl | ⟨hxo, rfl⟩⟩
      · exact hx
      · exact h x hxo hx
    rw [this]
    exact @isOpen_biUnion _ _ (generateFrom _) _ _ fun x _ ↦ GenerateOpen.basic _ ⟨x, rfl⟩

lemma isOpen_B (n : ℕ) : IsOpen (B n) := by
  refine isOpen_iff.2 fun m hm h ↦ ?_
  rcases h with h | ⟨hn, h⟩ <;> simp only [v_mk] at h <;> subst h
  · exact Or.inr ⟨hm, rfl⟩
  · simp only [Nat.even_iff] at hm hn; omega

lemma mem_B_self (x : HjalmarEkdal) : x ∈ B (v x) := Or.inl rfl

lemma B_subset {U : Set HjalmarEkdal} (hU : IsOpen U) {x : HjalmarEkdal} (hx : x ∈ U) :
    B (v x) ⊆ U := by
  rintro z (h | ⟨ho, h⟩)
  · rwa [v_injective h]
  · rw [← mk_v z, h]
    exact isOpen_iff.1 hU _ ho hx

lemma B_subset_of_mem_nhds {U : Set HjalmarEkdal} {x : HjalmarEkdal} (hU : U ∈ 𝓝 x) :
    B (v x) ⊆ U := by
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
  exact (B_subset hW hxW).trans hWU

lemma B_mem_nhds (x : HjalmarEkdal) : B (v x) ∈ 𝓝 x := (isOpen_B _).mem_nhds (mem_B_self x)

theorem specializes_iff {x y : HjalmarEkdal} :
    x ⤳ y ↔ v x = v y ∨ (Even (v y) ∧ v x = v y + 1) := by
  rw [specializes_iff_forall_open]
  exact ⟨fun h ↦ h _ (isOpen_B (v y)) (mem_B_self y), fun h U hU hy ↦ B_subset hU hy h⟩

lemma finite_le (N : ℕ) : {z : HjalmarEkdal | v z ≤ N}.Finite :=
  (finite_Iic N).preimage v_injective.injOn

lemma isClosed_le (N : ℕ) : IsClosed {z : HjalmarEkdal | v z ≤ N} := by
  refine isOpen_compl_iff.1 (isOpen_iff.2 fun n _ h ↦ ?_)
  simp only [mem_compl_iff, mem_ofPred_eq, v_mk, not_le] at h ⊢
  omega

lemma B_subset_le (n : ℕ) : B n ⊆ {z | v z ≤ n + 1} := by
  rintro z (h | ⟨-, h⟩) <;> simp only [mem_ofPred_eq] <;> omega

/-- S000047 has P000001. -/
@[pibase_trait]
theorem t0Space : T0Space HjalmarEkdal := by
  rw [t0Space_iff_inseparable]
  intro x y h
  rw [inseparable_iff_specializes_and, specializes_iff, specializes_iff] at h
  apply v_injective
  simp only [Nat.even_iff] at h
  omega

/-- S000047 has P000002 false. -/
@[pibase_trait]
theorem not_t1Space : ¬T1Space HjalmarEkdal := by
  intro _
  have h : mk 1 ⤳ mk 0 := specializes_iff.2 (Or.inr ⟨by decide, rfl⟩)
  have := h.eq
  simp at this

/-- S000047 has P000014. -/
@[pibase_trait]
theorem completelyNormalSpace : CompletelyNormalSpace HjalmarEkdal := by
  refine ⟨fun s t hst hts ↦ ?_⟩
  have hU : ∀ u : Set HjalmarEkdal, ⋃ x ∈ u, B (v x) ∈ 𝓝ˢ u := fun u ↦
    (isOpen_biUnion fun x _ ↦ isOpen_B (v x)).mem_nhdsSet.2 fun x hx ↦
      mem_biUnion hx (mem_B_self x)
  have hsp : ∀ {u w : Set HjalmarEkdal}, Disjoint (closure u) w → ∀ x ∈ u, ∀ y ∈ w, ¬x ⤳ y :=
    fun hd x hx y hy h ↦ disjoint_left.1 hd
      (closure_mono (singleton_subset_iff.2 hx) (specializes_iff_mem_closure.1 h)) hy
  refine Filter.disjoint_iff.2 ⟨_, hU s, _, hU t, disjoint_left.2 ?_⟩
  simp only [mem_iUnion, exists_prop, not_exists, not_and]
  rintro z ⟨x, hx, hzx⟩ y hy hzy
  have h1 := hsp hst x hx y hy
  have h2 := hsp (disjoint_comm.1 hts) y hy x hx
  rw [specializes_iff] at h1 h2
  have h3 : x ≠ y := fun h ↦ disjoint_left.1 hst (subset_closure hx) (h ▸ hy)
  have h4 : v x ≠ v y := fun h ↦ h3 (v_injective h)
  simp only [B, mem_ofPred_eq, Nat.even_iff] at hzx hzy h1 h2
  omega

/-- S000047 has P000021 false. -/
@[pibase_trait]
theorem not_weaklyCountablyCompactSpace : ¬WeaklyCountablyCompactSpace HjalmarEkdal := by
  intro h
  have hA : {x : HjalmarEkdal | Even (v x)}.Infinite :=
    infinite_of_injective_forall_mem (f := fun n : ℕ ↦ mk (2 * n))
      (fun m n h ↦ by simpa using h) fun n ↦ by simp
  obtain ⟨x, hx⟩ := h.exists_accPt _ hA
  obtain ⟨y, ⟨hyB, hyA⟩, hyx⟩ := accPt_iff_nhds.1 hx _ (B_mem_nhds x)
  have : v y ≠ v x := fun h ↦ hyx (v_injective h)
  simp only [B, mem_ofPred_eq, Nat.even_iff] at hyB hyA
  omega

/-- S000047 has P000024. -/
@[pibase_trait]
theorem locallyRelativelyCompactSpace : LocallyRelativelyCompactSpace HjalmarEkdal := by
  refine ⟨fun x ↦ ⟨fun t ↦ ⟨fun ht ↦ ⟨B (v x), ⟨B_mem_nhds x, ?_⟩, B_subset_of_mem_nhds ht⟩,
    fun ⟨_, hi, hit⟩ ↦ mem_of_superset hi.1 hit⟩⟩⟩
  exact ((finite_le _).subset
    (closure_minimal (B_subset_le (v x)) (isClosed_le _))).isCompact

/-- S000047 has P000049. -/
@[pibase_trait]
theorem extremallyDisconnected : ExtremallyDisconnected HjalmarEkdal := by
  refine ⟨fun U hU ↦ isOpen_iff.2 fun n hn h ↦ ?_⟩
  obtain ⟨z, hzB, hzU⟩ := mem_closure_iff_nhds.1 h _ (B_mem_nhds (mk n))
  rcases hzB with hz | ⟨-, hz⟩ <;> simp only [v_mk] at hz <;> rw [← mk_v z, hz] at hzU
  · exact subset_closure (isOpen_iff.1 hU n hn hzU)
  · exact subset_closure hzU

/-- S000047 has P000094. -/
@[pibase_trait]
theorem locallyFiniteSpace : LocallyFiniteSpace HjalmarEkdal :=
  ⟨fun x ↦ ⟨_, B_mem_nhds x, (finite_le _).subset (B_subset_le _)⟩⟩

/-- S000047 has P000126 false. -/
@[pibase_trait]
theorem not_doorSpace : ¬DoorSpace HjalmarEkdal := by
  intro h
  rcases h.isOpen_or_isClosed {mk 0, mk 3} with h | h
  · have := isOpen_iff.1 h 0 (by decide) (by simp)
    simp at this
  · have := isOpen_iff.1 h.isOpen_compl 2 (by decide) (by simp)
    simp at this

/-- The blocks `{0, 1}, {2, 3}, …`. -/
def P (k : ℕ) : Set HjalmarEkdal := {z | v z / 2 = k}

lemma isOpen_P (k : ℕ) : IsOpen (P k) := by
  refine isOpen_iff.2 fun n hn h ↦ ?_
  simp only [P, mem_ofPred_eq, v_mk, Nat.even_iff] at h hn ⊢
  omega

/-- S000047 has P000146. -/
@[pibase_trait]
theorem ultraparacompactSpace : UltraparacompactSpace HjalmarEkdal := by
  refine ⟨fun 𝒰 h𝒰 ↦ ⟨range P, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · rintro _ ⟨k, rfl⟩
    exact isOpen_P k
  · exact sUnion_eq_univ_iff.2 fun z ↦ ⟨_, ⟨v z / 2, rfl⟩, rfl⟩
  · rintro _ ⟨k, rfl⟩
    let z0 := mk (2 * k)
    obtain ⟨U, hU, hzU⟩ := sUnion_eq_univ_iff.1 h𝒰.2 z0
    refine ⟨U, hU, fun z hz ↦ B_subset (h𝒰.1 U hU) hzU ?_⟩
    simp only [P, B, mem_ofPred_eq, z0, v_mk, Nat.even_iff] at hz ⊢
    omega
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    refine disjoint_left.2 fun z hi hj ↦ hij ?_
    simp only [P] at hi hj
    rw [← hi, ← hj]

/-- S000047 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite HjalmarEkdal where
  toCountable := v_injective.countable

/-- S000047 has P000216. -/
@[pibase_trait]
theorem hereditarilyParacompactSpace : HereditarilyParacompactSpace HjalmarEkdal := by
  refine ⟨fun S ↦ ParacompactSpace.of_hasBasis (fun x ↦ (𝓝 x).basis_sets) fun f hf ↦ ?_⟩
  refine ⟨S, fun x ↦ Subtype.val ⁻¹' B (v x.val), fun x ↦ (isOpen_B _).preimage
    continuous_subtypeVal, iUnion_eq_univ_iff.2 fun x ↦ ⟨x, mem_B_self x.val⟩, ?_, ?_⟩
  · refine fun y ↦ ⟨_, ((isOpen_B _).preimage continuous_subtypeVal).mem_nhds
      (mem_B_self y.val), ?_⟩
    refine ((finite_le (v y.val + 1)).preimage Subtype.val_injective.injOn).subset ?_
    rintro b ⟨z, hzb, hzy⟩
    simp only [B, mem_preimage, mem_ofPred_eq, Nat.even_iff] at hzb hzy ⊢
    omega
  · intro b
    refine ⟨b, ?_⟩
    obtain ⟨u, hu, hsub⟩ := (nhds_subtype _ b ▸ hf b : f b ∈ comap Subtype.val (𝓝 b.val))
    exact (preimage_mono (B_subset_of_mem_nhds hu)).trans hsub

end PiBase.HjalmarEkdal
