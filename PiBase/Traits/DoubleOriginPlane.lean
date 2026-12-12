module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.StronglyChoquetSpace
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.DevelopableSpace
public import PiBase.Properties.FixedPointProperty
public import PiBase.Properties.LocallyMetrizableSpace
public import PiBase.Properties.RothbergerSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace
public import PiBase.Properties.PseudocompactSpace
public import PiBase.Properties.SemiregularSpace
public import PiBase.Spaces.DoubleOriginPlane
public import PiBase.Lemmas.Rothberger
public import PiBase.Lemmas.Developable
public import PiBase.Lemmas.Arc
public import PiBase.Properties.LocallyMetrizableSpace

/-!
# Traits of `DoubleOriginPlane` (S000066)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.DoubleOriginPlane

/-- The underlying type. -/
abbrev Y := (ℝ × ℝ) ⊕ Unit

/-- The origin of the plane. -/
abbrev z : ℝ × ℝ := (0, 0)

/-- The generating sets of the topology. -/
def gens : Set (Set Y) :=
  {S | ∃ V : Set (ℝ × ℝ), IsOpen V ∧ z ∉ V ∧ S = {x : Y | ∃ p ∈ V, x = Sum.inl p}} ∪
    {S | ∃ n : ℕ, 0 < n ∧
      S = {x : Y | x = Sum.inl z ∨
        ∃ p : ℝ × ℝ, x = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ 0 < p.2}} ∪
    {S | ∃ n : ℕ, 0 < n ∧
      S = {x : Y | x = Sum.inr () ∨
        ∃ p : ℝ × ℝ, x = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ p.2 < 0}}

/-- The underlying point. -/
def r : DoubleOriginPlane → Y := WithTopology.ofTopology

/-- The point of the space with given underlying point. -/
def mk : Y → DoubleOriginPlane := WithTopology.toTopology _

/-- The ordinary point `p` (the origin `0` for `p = 0`). -/
def ι (p : ℝ × ℝ) : DoubleOriginPlane := mk (Sum.inl p)

/-- The second origin `0*`. -/
def o₂ : DoubleOriginPlane := mk (Sum.inr ())

@[simp] lemma r_mk (x : Y) : r (mk x) = x := rfl
@[simp] lemma mk_r (x : DoubleOriginPlane) : mk (r x) = x := rfl
@[simp] lemma r_ι (p : ℝ × ℝ) : r (ι p) = Sum.inl p := rfl
@[simp] lemma r_o₂ : r o₂ = Sum.inr () := rfl

lemma r_injective : Function.Injective r := WithTopology.ofTopology_injective _

lemma ι_injective : Function.Injective ι := fun p q h ↦ by
  have := congrArg r h
  simpa using this

lemma ι_ne_o₂ (p : ℝ × ℝ) : ι p ≠ o₂ := fun h ↦ by
  have := congrArg r h
  simp at this

lemma exists_eq (x : DoubleOriginPlane) : (∃ p, x = ι p) ∨ x = o₂ := by
  obtain ⟨y, rfl⟩ : ∃ y, x = mk y := ⟨r x, rfl⟩
  rcases y with p | ⟨⟩
  · exact .inl ⟨p, rfl⟩
  · exact .inr rfl

lemma radius_mono {n m : ℕ} (hn : 0 < n) (h : n ≤ m) :
    1 / (m : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (n : ℝ) ≤ m := by exact_mod_cast h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ this.le h' 2)

lemma isOpen_up (n : ℕ) : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ 0 < q.2} :=
  (isOpen_lt (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_const continuous_snd)

lemma isOpen_down (n : ℕ) :
    IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ q.2 < 0} :=
  (isOpen_lt (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) (by fun_prop) continuous_const).inter
    (isOpen_lt continuous_snd continuous_const)

lemma isOpen_gen_iff {s : Set Y} :
    IsOpen[generateFrom gens] s ↔
      (∀ p, p ≠ z → Sum.inl p ∈ s → ∃ ε > 0, ∀ q, q ≠ z → dist q p < ε → Sum.inl q ∈ s) ∧
      (Sum.inl z ∈ s → ∃ n : ℕ, 0 < n ∧
        ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 → 0 < q.2 → Sum.inl q ∈ s) ∧
      (Sum.inr () ∈ s → ∃ n : ℕ, 0 < n ∧
        ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 → q.2 < 0 → Sum.inl q ∈ s) := by
  constructor
  · intro h
    change TopologicalSpace.GenerateOpen _ _ at h
    induction h with
    | basic s hs =>
      rcases hs with (⟨V, hV, h0, rfl⟩ | ⟨n, hn, rfl⟩) | ⟨n, hn, rfl⟩
      · refine ⟨fun p hp hpV ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨p', hp', hpp'⟩ := hpV
          obtain rfl := Sum.inl_injective hpp'
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hp'
          exact ⟨ε, hε, fun q _ hq ↦ ⟨q, hball hq, rfl⟩⟩
        · obtain ⟨p', hp', hpp'⟩ := h
          obtain rfl := Sum.inl_injective hpp'
          exact absurd hp' h0
        · obtain ⟨p', hp', hpp'⟩ := h
          cases hpp'
      · refine ⟨fun p hp hps ↦ ?_, fun h ↦ ⟨n, hn, fun q h1 h2 ↦ .inr ⟨q, rfl, h1, h2⟩⟩,
          fun h ↦ ?_⟩
        · rcases hps with h | ⟨p', hp', h1, h2⟩
          · exact absurd (Sum.inl_injective h) hp
          · obtain rfl := Sum.inl_injective hp'
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_up n) _ ⟨h1, h2⟩
            exact ⟨ε, hε, fun q _ hq ↦ .inr ⟨q, rfl, hball hq⟩⟩
        · rcases h with h | ⟨p', hp', -⟩
          · cases h
          · cases hp'
      · refine ⟨fun p hp hps ↦ ?_, fun h ↦ ?_, fun h ↦ ⟨n, hn, fun q h1 h2 ↦ .inr ⟨q, rfl, h1, h2⟩⟩⟩
        · rcases hps with h | ⟨p', hp', h1, h2⟩
          · cases h
          · obtain rfl := Sum.inl_injective hp'
            obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_down n) _ ⟨h1, h2⟩
            exact ⟨ε, hε, fun q _ hq ↦ .inr ⟨q, rfl, hball hq⟩⟩
        · rcases h with h | ⟨p', hp', -, h2⟩
          · cases h
          · obtain rfl := Sum.inl_injective hp'
            simp at h2
    | univ =>
      exact ⟨fun p _ _ ↦ ⟨1, one_pos, fun q _ _ ↦ mem_univ _⟩,
        fun _ ↦ ⟨1, one_pos, fun q _ _ ↦ mem_univ _⟩,
        fun _ ↦ ⟨1, one_pos, fun q _ _ ↦ mem_univ _⟩⟩
    | inter s t _ _ ihs iht =>
      refine ⟨fun p hp hpst ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨ε₁, hε₁, h₁⟩ := ihs.1 p hp hpst.1
        obtain ⟨ε₂, hε₂, h₂⟩ := iht.1 p hp hpst.2
        exact ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun q hq hd ↦
          ⟨h₁ q hq (lt_of_lt_of_le hd (min_le_left _ _)),
            h₂ q hq (lt_of_lt_of_le hd (min_le_right _ _))⟩⟩
      · obtain ⟨n₁, hn₁, h₁⟩ := ihs.2.1 h.1
        obtain ⟨n₂, hn₂, h₂⟩ := iht.2.1 h.2
        refine ⟨max n₁ n₂, lt_max_of_lt_left hn₁, fun q hq hq2 ↦ ⟨h₁ q ?_ hq2, h₂ q ?_ hq2⟩⟩
        · exact lt_of_lt_of_le hq (radius_mono hn₁ (le_max_left _ _))
        · exact lt_of_lt_of_le hq (radius_mono hn₂ (le_max_right _ _))
      · obtain ⟨n₁, hn₁, h₁⟩ := ihs.2.2 h.1
        obtain ⟨n₂, hn₂, h₂⟩ := iht.2.2 h.2
        refine ⟨max n₁ n₂, lt_max_of_lt_left hn₁, fun q hq hq2 ↦ ⟨h₁ q ?_ hq2, h₂ q ?_ hq2⟩⟩
        · exact lt_of_lt_of_le hq (radius_mono hn₁ (le_max_left _ _))
        · exact lt_of_lt_of_le hq (radius_mono hn₂ (le_max_right _ _))
    | sUnion S _ ih =>
      refine ⟨fun p hp hpS ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨t, ht, hpt⟩ := hpS
        obtain ⟨ε, hε, h'⟩ := (ih t ht).1 p hp hpt
        exact ⟨ε, hε, fun q hq hd ↦ ⟨t, ht, h' q hq hd⟩⟩
      · obtain ⟨t, ht, hpt⟩ := h
        obtain ⟨n, hn, h'⟩ := (ih t ht).2.1 hpt
        exact ⟨n, hn, fun q h1 h2 ↦ ⟨t, ht, h' q h1 h2⟩⟩
      · obtain ⟨t, ht, hpt⟩ := h
        obtain ⟨n, hn, h'⟩ := (ih t ht).2.2 hpt
        exact ⟨n, hn, fun q h1 h2 ↦ ⟨t, ht, h' q h1 h2⟩⟩
  · rintro ⟨ha, hb, hc⟩
    rw [@isOpen_iff_forall_mem_open]
    rintro x hx
    rcases x with p | ⟨⟩
    · by_cases hp : p = z
      · subst hp
        obtain ⟨n, hn, h⟩ := hb hx
        refine ⟨_, ?_, isOpen_generateFrom_of_mem (.inl (.inr ⟨n, hn, rfl⟩)), .inl rfl⟩
        rintro y (rfl | ⟨q, rfl, h1, h2⟩)
        · exact hx
        · exact h q h1 h2
      · obtain ⟨ε, hε, h⟩ := ha p hp hx
        refine ⟨_, ?_, isOpen_generateFrom_of_mem (.inl (.inl ⟨Metric.ball p ε \ {z},
          Metric.isOpen_ball.sdiff isClosed_singleton, fun h ↦ h.2 rfl, rfl⟩)),
          ⟨p, ⟨Metric.mem_ball_self hε, hp⟩, rfl⟩⟩
        rintro y ⟨q, ⟨hq1, hq2⟩, rfl⟩
        exact h q hq2 (Metric.mem_ball.1 hq1)
    · obtain ⟨n, hn, h⟩ := hc hx
      refine ⟨_, ?_, isOpen_generateFrom_of_mem (.inr ⟨n, hn, rfl⟩), .inl rfl⟩
      rintro y (rfl | ⟨q, rfl, h1, h2⟩)
      · exact hx
      · exact h q h1 h2

lemma isOpen_iff {s : Set DoubleOriginPlane} :
    IsOpen s ↔
      (∀ p, p ≠ z → ι p ∈ s → ∃ ε > 0, ∀ q, q ≠ z → dist q p < ε → ι q ∈ s) ∧
      (ι z ∈ s → ∃ n : ℕ, 0 < n ∧
        ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 → 0 < q.2 → ι q ∈ s) ∧
      (o₂ ∈ s → ∃ n : ℕ, 0 < n ∧
        ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 → q.2 < 0 → ι q ∈ s) := by
  rw [WithTopology.isOpen_iff]
  exact isOpen_gen_iff (s := mk ⁻¹' s)

/-- The neighborhood `V_n(0)` of the origin. -/
def Vu (n : ℕ) : Set DoubleOriginPlane :=
  {x | r x = Sum.inl z ∨ ∃ p : ℝ × ℝ, r x = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧
    0 < p.2}

/-- The neighborhood `V_n(0*)` of the second origin. -/
def Vd (n : ℕ) : Set DoubleOriginPlane :=
  {x | r x = Sum.inr () ∨ ∃ p : ℝ × ℝ, r x = Sum.inl p ∧ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧
    p.2 < 0}

lemma isOpen_Vu {n : ℕ} (hn : 0 < n) : IsOpen (Vu n) :=
  (WithTopology.isOpen_iff _).2 (isOpen_generateFrom_of_mem (.inl (.inr ⟨n, hn, rfl⟩)))

lemma isOpen_Vd {n : ℕ} (hn : 0 < n) : IsOpen (Vd n) :=
  (WithTopology.isOpen_iff _).2 (isOpen_generateFrom_of_mem (.inr ⟨n, hn, rfl⟩))

lemma mem_Vu_ι {n : ℕ} {p : ℝ × ℝ} :
    ι p ∈ Vu n ↔ p = z ∨ (p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ 0 < p.2) := by
  constructor
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · exact .inl (Sum.inl_injective h)
    · obtain rfl := Sum.inl_injective hq
      exact .inr ⟨h1, h2⟩
  · rintro (rfl | ⟨h1, h2⟩)
    · exact .inl rfl
    · exact .inr ⟨p, rfl, h1, h2⟩

lemma mem_Vd_ι {n : ℕ} {p : ℝ × ℝ} :
    ι p ∈ Vd n ↔ p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2 ∧ p.2 < 0 := by
  constructor
  · rintro (h | ⟨q, hq, h1, h2⟩)
    · cases h
    · obtain rfl := Sum.inl_injective hq
      exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact .inr ⟨p, rfl, h1, h2⟩

lemma ι_mem_Vu_of {n : ℕ} {p : ℝ × ℝ} (h1 : p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2)
    (h2 : 0 < p.2) : ι p ∈ Vu n := mem_Vu_ι.2 (.inr ⟨h1, h2⟩)

lemma ι_mem_Vd_of {n : ℕ} {p : ℝ × ℝ} (h1 : p.1 ^ 2 + p.2 ^ 2 < 1 / (n : ℝ) ^ 2)
    (h2 : p.2 < 0) : ι p ∈ Vd n := mem_Vd_ι.2 ⟨h1, h2⟩

lemma ι_z_mem_Vu (n : ℕ) : ι z ∈ Vu n := mem_Vu_ι.2 (.inl rfl)

lemma o₂_mem_Vd (n : ℕ) : o₂ ∈ Vd n := .inl rfl

lemma o₂_notMem_Vu (n : ℕ) : o₂ ∉ Vu n := by
  rintro (h | ⟨p, hp, -⟩)
  · cases h
  · cases hp

lemma ι_z_notMem_Vd (n : ℕ) : ι z ∉ Vd n := fun h ↦ by
  have := mem_Vd_ι.1 h
  simp at this

lemma isOpen_image_ι {V : Set (ℝ × ℝ)} (hV : IsOpen V) (h0 : z ∉ V) : IsOpen (ι '' V) := by
  rw [isOpen_iff]
  refine ⟨fun p hp hpV ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨p', hp', hpp'⟩ := hpV
    obtain rfl := ι_injective hpp'
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hp'
    exact ⟨ε, hε, fun q _ hq ↦ ⟨q, hball hq, rfl⟩⟩
  · obtain ⟨p', hp', hpp'⟩ := h
    obtain rfl := ι_injective hpp'
    exact absurd hp' h0
  · obtain ⟨p', hp', hpp'⟩ := h
    exact (ι_ne_o₂ _ hpp').elim

/-- The underlying point of the plane. -/
def π (x : DoubleOriginPlane) : ℝ × ℝ := Sum.elim id (fun _ ↦ z) (r x)

@[simp] lemma π_ι (p : ℝ × ℝ) : π (ι p) = p := rfl
@[simp] lemma π_o₂ : π o₂ = z := rfl

lemma exists_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ q : ℝ × ℝ, q.1 ^ 2 + q.2 ^ 2 < 1 / (n : ℝ) ^ 2 → dist q z < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨n + 1, Nat.succ_pos _, fun q hq ↦ ?_⟩
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) < ε := by simpa using hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have e : (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    rw [one_div, inv_pow, one_div]
  have h2 : q.1 ^ 2 < (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [e]; nlinarith [sq_nonneg q.2]
  have h3 : q.2 ^ 2 < (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [e]; nlinarith [sq_nonneg q.1]
  have h4 := abs_lt_of_sq_lt_sq h2 (by positivity)
  have h5 := abs_lt_of_sq_lt_sq h3 (by positivity)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
  simp only [sub_zero]
  exact ⟨lt_trans (by simpa using h4) h1, lt_trans (by simpa using h5) h1⟩

lemma continuous_π : Continuous π := by
  rw [continuous_def]
  intro O hO
  rw [isOpen_iff]
  refine ⟨fun p hp hpO ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO p hpO
    exact ⟨ε, hε, fun q _ hq ↦ hball hq⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z h
    obtain ⟨n, hn, hn'⟩ := exists_radius hε
    exact ⟨n, hn, fun q h1 _ ↦ hball (Metric.mem_ball.2 (hn' q h1))⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO z h
    obtain ⟨n, hn, hn'⟩ := exists_radius hε
    exact ⟨n, hn, fun q h1 _ ↦ hball (Metric.mem_ball.2 (hn' q h1))⟩

lemma disjoint_Vu_Vd (n m : ℕ) : Disjoint (Vu n) (Vd m) := by
  rw [Set.disjoint_left]
  intro w hu hd
  rcases exists_eq w with ⟨p, rfl⟩ | rfl
  · rcases mem_Vu_ι.1 hu with rfl | h
    · exact ι_z_notMem_Vd m hd
    · exact absurd (mem_Vd_ι.1 hd).2 (not_lt.2 h.2.le)
  · exact o₂_notMem_Vu n hu

lemma exists_Vu_subset {s : Set DoubleOriginPlane} (hs : s ∈ 𝓝 (ι z)) :
    ∃ n : ℕ, 0 < n ∧ Vu n ⊆ s := by
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  obtain ⟨n, hn, h⟩ := (isOpen_iff.1 hO).2.1 hxO
  refine ⟨n, hn, fun w hw ↦ hOs ?_⟩
  rcases exists_eq w with ⟨p, rfl⟩ | rfl
  · rcases mem_Vu_ι.1 hw with rfl | ⟨h1, h2⟩
    · exact hxO
    · exact h p h1 h2
  · exact absurd hw (o₂_notMem_Vu n)

lemma exists_Vd_subset {s : Set DoubleOriginPlane} (hs : s ∈ 𝓝 o₂) :
    ∃ n : ℕ, 0 < n ∧ Vd n ⊆ s := by
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  obtain ⟨n, hn, h⟩ := (isOpen_iff.1 hO).2.2 hxO
  refine ⟨n, hn, fun w hw ↦ hOs ?_⟩
  rcases exists_eq w with ⟨p, rfl⟩ | rfl
  · exact h p (mem_Vd_ι.1 hw).1 (mem_Vd_ι.1 hw).2
  · exact hxO

lemma Vu_anti {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : Vu m ⊆ Vu n := by
  intro w hw
  rcases exists_eq w with ⟨p, rfl⟩ | rfl
  · rcases mem_Vu_ι.1 hw with rfl | ⟨h1, h2⟩
    · exact ι_z_mem_Vu n
    · exact ι_mem_Vu_of (lt_of_lt_of_le h1 (radius_mono hn h)) h2
  · exact absurd hw (o₂_notMem_Vu m)

lemma Vd_anti {n m : ℕ} (hn : 0 < n) (h : n ≤ m) : Vd m ⊆ Vd n := by
  intro w hw
  rcases exists_eq w with ⟨p, rfl⟩ | rfl
  · exact ι_mem_Vd_of (lt_of_lt_of_le (mem_Vd_ι.1 hw).1 (radius_mono hn h)) (mem_Vd_ι.1 hw).2
  · exact o₂_mem_Vd n

lemma exists_small {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (1 / (2 * (N : ℝ))) ^ 2 + δ ^ 2 < 1 / (N : ℝ) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨min (ε / 2) (1 / (2 * (N : ℝ))), lt_min (by positivity) (by positivity),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
  have h1 : min (ε / 2) (1 / (2 * (N : ℝ))) ≤ 1 / (2 * (N : ℝ)) := min_le_right _ _
  have h2 : 0 < min (ε / 2) (1 / (2 * (N : ℝ))) := lt_min (by positivity) (by positivity)
  have h3 : min (ε / 2) (1 / (2 * (N : ℝ))) ^ 2 ≤ (1 / (2 * (N : ℝ))) ^ 2 :=
    pow_le_pow_left₀ h2.le h1 2
  have h4 : (1 / (2 * (N : ℝ))) ^ 2 = 1 / (4 * (N : ℝ) ^ 2) := by
    field_simp; ring
  have h5 : 1 / (4 * (N : ℝ) ^ 2) < 1 / (2 * (N : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity); nlinarith [sq_pos_of_pos hN']
  have h6 : 1 / (2 * (N : ℝ) ^ 2) + 1 / (4 * (N : ℝ) ^ 2) ≤ 1 / (N : ℝ) ^ 2 := by
    rw [← sub_nonneg]
    have : 1 / (N : ℝ) ^ 2 - (1 / (2 * (N : ℝ) ^ 2) + 1 / (4 * (N : ℝ) ^ 2)) =
        1 / (4 * (N : ℝ) ^ 2) := by field_simp; ring
    rw [this]; positivity
  linarith

lemma mem_closure_Vu {N : ℕ} (hN : 0 < N) : ι (1 / (2 * (N : ℝ)), 0) ∈ closure (Vu N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mem_closure_iff_nhds]
  intro s hs
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  have hne : ((1 / (2 * (N : ℝ)), (0 : ℝ)) : ℝ × ℝ) ≠ z := fun h ↦ by
    have := congrArg Prod.fst h
    simp at this
    linarith
  obtain ⟨ε, hε, hball⟩ := (isOpen_iff.1 hO).1 _ hne hxO
  obtain ⟨δ, hδ, hδε, hδN⟩ := exists_small hN hε
  have hq : ((1 / (2 * (N : ℝ)), δ) : ℝ × ℝ) ≠ z := fun h ↦ by
    have := congrArg Prod.fst h
    simp at this
    linarith
  refine ⟨ι (1 / (2 * (N : ℝ)), δ), hOs (hball _ hq ?_), ι_mem_Vu_of ?_ hδ⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, abs_of_pos hδ]
    exact max_lt hε hδε
  · simpa using hδN

lemma mem_closure_Vd {N : ℕ} (hN : 0 < N) : ι (1 / (2 * (N : ℝ)), 0) ∈ closure (Vd N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [mem_closure_iff_nhds]
  intro s hs
  obtain ⟨O, hOs, hO, hxO⟩ := mem_nhds_iff.1 hs
  have hne : ((1 / (2 * (N : ℝ)), (0 : ℝ)) : ℝ × ℝ) ≠ z := fun h ↦ by
    have := congrArg Prod.fst h
    simp at this
    linarith
  obtain ⟨ε, hε, hball⟩ := (isOpen_iff.1 hO).1 _ hne hxO
  obtain ⟨δ, hδ, hδε, hδN⟩ := exists_small hN hε
  have hq : ((1 / (2 * (N : ℝ)), -δ) : ℝ × ℝ) ≠ z := fun h ↦ by
    have := congrArg Prod.fst h
    simp at this
    linarith
  refine ⟨ι (1 / (2 * (N : ℝ)), -δ), hOs (hball _ hq ?_), ι_mem_Vd_of ?_ (by simpa using hδ)⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero, abs_neg,
      abs_of_pos hδ]
    exact max_lt hε hδε
  · simpa using hδN

open scoped Classical in
/-- The fixed point free homeomorphism `p ↦ -p`, `0 ↔ 0*`. -/
noncomputable def flip (x : DoubleOriginPlane) : DoubleOriginPlane :=
  if x = ι z then o₂ else if x = o₂ then ι z else ι (-π x)

lemma flip_ι {p : ℝ × ℝ} (hp : p ≠ z) : flip (ι p) = ι (-p) := by
  have : ι p ≠ ι z := fun h ↦ hp (ι_injective h)
  simp [flip, this, ι_ne_o₂]

lemma flip_z : flip (ι z) = o₂ := by simp [flip]

lemma flip_o₂ : flip o₂ = ι z := by simp [flip, (ι_ne_o₂ z).symm]

lemma continuous_flip : Continuous flip := by
  rw [continuous_def]
  intro s hs
  obtain ⟨ha, hb, hc⟩ := isOpen_iff.1 hs
  rw [isOpen_iff]
  have hne : ∀ q : ℝ × ℝ, q ≠ z → -q ≠ z := fun q hq h ↦ hq (by rw [← neg_neg q, h]; simp [z])
  refine ⟨fun p hp hps ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_preimage, flip_ι hp] at hps
    obtain ⟨ε, hε, h⟩ := ha (-p) (hne p hp) hps
    refine ⟨ε, hε, fun q hq hd ↦ ?_⟩
    rw [mem_preimage, flip_ι hq]
    exact h (-q) (hne q hq) (by simpa using hd)
  · rw [mem_preimage, flip_z] at h
    obtain ⟨n, hn, h⟩ := hc h
    refine ⟨n, hn, fun q h1 h2 ↦ ?_⟩
    have hq : q ≠ z := fun h' ↦ by simp [h'] at h2
    rw [mem_preimage, flip_ι hq]
    exact h (-q) (by simpa using h1) (by simpa using h2)
  · rw [mem_preimage, flip_o₂] at h
    obtain ⟨n, hn, h⟩ := hb h
    refine ⟨n, hn, fun q h1 h2 ↦ ?_⟩
    have hq : q ≠ z := fun h' ↦ by simp [h'] at h2
    rw [mem_preimage, flip_ι hq]
    exact h (-q) (by simpa using h1) (by simpa using h2)

lemma isOpen_preimage_ι_diff {s : Set DoubleOriginPlane} (hs : IsOpen s) :
    IsOpen (ι ⁻¹' s \ {z}) := by
  rw [Metric.isOpen_iff]
  rintro p ⟨hps, hpz⟩
  have hpz' : p ≠ z := hpz
  obtain ⟨ε, hε, h⟩ := (isOpen_iff.1 hs).1 p hpz' hps
  have hd : 0 < dist p z := dist_pos.2 hpz'
  refine ⟨min ε (dist p z), lt_min hε hd, fun q hq ↦ ?_⟩
  rw [Metric.mem_ball] at hq
  have hqz : q ≠ z := fun h' ↦ by
    subst h'
    exact absurd (lt_of_lt_of_le hq (min_le_right _ _)) (by rw [dist_comm]; exact lt_irrefl _)
  exact ⟨h q hqz (lt_of_lt_of_le hq (min_le_left _ _)), hqz⟩

lemma continuousOn_ι : ContinuousOn ι ({z}ᶜ : Set (ℝ × ℝ)) := by
  rw [continuousOn_open_iff isOpen_compl_singleton]
  intro s hs
  have := isOpen_preimage_ι_diff hs
  convert this using 1
  ext p
  simp [and_comm]

open scoped Classical in
/-- The sets of the development. -/
noncomputable def Un (n : ℕ) (x : DoubleOriginPlane) : Set DoubleOriginPlane :=
  if x = ι z then Vu (n + 1) else if x = o₂ then Vd (n + 1) else
    ι '' (Metric.ball (π x) (1 / ((n : ℝ) + 1)) \ {z})

lemma Un_z (n : ℕ) : Un n (ι z) = Vu (n + 1) := by simp [Un]

lemma Un_o₂ (n : ℕ) : Un n o₂ = Vd (n + 1) := by simp [Un, (ι_ne_o₂ z).symm]

lemma Un_ι {p : ℝ × ℝ} (hp : p ≠ z) (n : ℕ) :
    Un n (ι p) = ι '' (Metric.ball p (1 / ((n : ℝ) + 1)) \ {z}) := by
  have : ι p ≠ ι z := fun h ↦ hp (ι_injective h)
  simp [Un, this, ι_ne_o₂]

lemma exists_not_mem_Vu {p : ℝ × ℝ} (hp : p ≠ z) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ (p.1 ^ 2 + p.2 ^ 2 < 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    by_contra h
    apply hp
    have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    ext <;> simp [h1, h2]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
  refine ⟨N, fun n hn h ↦ ?_⟩
  have h1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
    have : (N : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      push_cast
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact one_div_le_one_div_of_le (by positivity) this
  linarith

lemma isEmbedding_π_restrict {T : Set DoubleOriginPlane} (hinj : Set.InjOn π T)
    (h : ∀ x ∈ T, ∀ O ∈ 𝓝 x, ∃ W ∈ 𝓝 (π x), ∀ y ∈ T, π y ∈ W → y ∈ O) :
    Topology.IsEmbedding (fun a : T ↦ π a.1) := by
  refine ⟨Topology.isInducing_iff_nhds.2 fun a ↦ ?_, fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)⟩
  refine le_antisymm (tendsto_iff_comap.1 ((continuous_π.comp continuous_subtypeVal).continuousAt))
    fun s hs ↦ ?_
  rw [nhds_subtype, mem_comap] at hs
  obtain ⟨O, hO, hOs⟩ := hs
  obtain ⟨W, hW, hWO⟩ := h a.1 a.2 O hO
  exact mem_comap.2 ⟨W, hW, fun b hb ↦ hOs (hWO b.1 b.2 hb)⟩

lemma exists_dist_small {m : ℕ} (hm : 0 < m) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : ℝ × ℝ, dist q z < r → q.1 ^ 2 + q.2 ^ 2 < 1 / (m : ℝ) ^ 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (2 * m), by positivity, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hq
  simp only [sub_zero] at hq
  have h1 : q.1 ^ 2 < (1 / (2 * (m : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hq.1 (abs_nonneg _) two_ne_zero
  have h2 : q.2 ^ 2 < (1 / (2 * (m : ℝ))) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hq.2 (abs_nonneg _) two_ne_zero
  have h3 : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ) ^ 2) := by field_simp; ring
  have h4 : 1 / (4 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) < 1 / (m : ℝ) ^ 2 := by
    have : 1 / (4 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) = 1 / (2 * (m : ℝ) ^ 2) := by
      field_simp; ring
    rw [this]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith [sq_pos_of_pos hm']
  linarith

lemma exists_nhds_ordinary {a : ℝ × ℝ} (ha : a ≠ z) {O : Set DoubleOriginPlane}
    (hO : O ∈ 𝓝 (ι a)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ dist a z ∧ ∀ b, b ≠ z → dist b a < r → ι b ∈ O := by
  obtain ⟨O', hO's, hO', hxO'⟩ := mem_nhds_iff.1 hO
  obtain ⟨ε, hε, h⟩ := (isOpen_iff.1 hO').1 a ha hxO'
  exact ⟨min ε (dist a z), lt_min hε (dist_pos.2 ha), min_le_right _ _,
    fun b hb hd ↦ hO's (h b hb (lt_of_lt_of_le hd (min_le_left _ _)))⟩

lemma tendsto_ι_of_ne {α : Type*} {l : Filter α} {f : α → ℝ × ℝ} {a : ℝ × ℝ} (ha : a ≠ z)
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun t ↦ ι (f t)) l (𝓝 (ι a)) :=
  (continuousOn_ι.continuousAt (isOpen_compl_singleton.mem_nhds ha)).tendsto.comp hf

lemma tendsto_ι_of_up {α : Type*} {l : Filter α} {f : α → ℝ × ℝ} (hf : Tendsto f l (𝓝 z))
    (hup : ∀ᶠ t in l, f t = z ∨ 0 < (f t).2) : Tendsto (fun t ↦ ι (f t)) l (𝓝 (ι z)) := by
  intro s hs
  obtain ⟨m, hm, hms⟩ := exists_Vu_subset hs
  obtain ⟨r, hr, hr'⟩ := exists_dist_small hm
  have h1 : ∀ᶠ t in l, dist (f t) z < r := hf (Metric.ball_mem_nhds _ hr)
  rw [mem_map]
  filter_upwards [h1, hup] with t ht1 ht2
  refine hms ?_
  rcases ht2 with h | h
  · show ι (f t) ∈ Vu m
    rw [h]; exact ι_z_mem_Vu m
  · exact ι_mem_Vu_of (hr' _ ht1) h

lemma joinedIn_Vu {m : ℕ} {q : ℝ × ℝ} (h1 : q.1 ^ 2 + q.2 ^ 2 < 1 / (m : ℝ) ^ 2) (h2 : 0 < q.2) :
    JoinedIn (Vu m) (ι z) (ι q) := by
  refine JoinedIn.ofLine (f := fun t : ℝ ↦ ι (t • q)) ?_ ?_ ?_ ?_
  · intro t ht
    have hc : Continuous (fun t : ℝ ↦ t • q) := by fun_prop
    change ContinuousWithinAt _ (Icc (0 : ℝ) 1) t
    by_cases h0 : t = 0
    · subst h0
      have h0 : Tendsto (fun t : ℝ ↦ t • q) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (0 : ℝ × ℝ)) := by
        simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1))
      have hz0 : ι ((0 : ℝ) • q) = ι z := by rw [zero_smul]; rfl
      show Tendsto (fun t : ℝ ↦ ι (t • q)) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 (ι ((0 : ℝ) • q)))
      rw [hz0]
      refine tendsto_ι_of_up h0 ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rcases ht.1.eq_or_lt with h | h
      · left; rw [← h, zero_smul]; rfl
      · right; simpa using mul_pos h h2
    · have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have hne : t • q ≠ z := fun h ↦ by
        have := congrArg Prod.snd h
        simp at this
        rcases this with h' | h'
        · exact h0 h'
        · linarith
      exact ((tendsto_ι_of_ne hne ((hc.tendsto t).mono_left nhdsWithin_le_nhds)))
  · show ι ((0 : ℝ) • q) = ι z
    rw [zero_smul]; rfl
  · simp
  · rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · simp only [← h, zero_smul]; exact ι_z_mem_Vu m
    · refine ι_mem_Vu_of ?_ (by simpa using mul_pos h h2)
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      have : (t * q.1) ^ 2 + (t * q.2) ^ 2 = t ^ 2 * (q.1 ^ 2 + q.2 ^ 2) := by ring
      rw [this]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.2]
      nlinarith [sq_nonneg q.1, sq_nonneg q.2]

lemma flip_flip (x : DoubleOriginPlane) : flip (flip x) = x := by
  rcases exists_eq x with ⟨p, rfl⟩ | rfl
  · by_cases hp : p = z
    · subst hp; rw [flip_z, flip_o₂]
    · have hne : -p ≠ z := fun h ↦ hp (by rw [← neg_neg p, h]; simp [z])
      rw [flip_ι hp, flip_ι hne, neg_neg]
  · rw [flip_o₂, flip_z]

lemma image_flip_Vu {m : ℕ} : flip '' Vu m = Vd m := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases exists_eq y with ⟨p, rfl⟩ | rfl
    · rcases mem_Vu_ι.1 hy with rfl | ⟨h1, h2⟩
      · rw [flip_z]; exact o₂_mem_Vd m
      · have hp : p ≠ z := fun h ↦ by simp [h, z] at h2
        rw [flip_ι hp]
        exact ι_mem_Vd_of (by simpa using h1) (by simpa using h2)
    · exact absurd hy (o₂_notMem_Vu m)
  · intro hx
    refine ⟨flip x, ?_, flip_flip x⟩
    rcases exists_eq x with ⟨p, rfl⟩ | rfl
    · have hp : p ≠ z := fun h ↦ by
        have := (mem_Vd_ι.1 hx).2
        simp [h, z] at this
      rw [flip_ι hp]
      exact ι_mem_Vu_of (by simpa using (mem_Vd_ι.1 hx).1) (by simpa using (mem_Vd_ι.1 hx).2)
    · rw [flip_o₂]; exact ι_z_mem_Vu m

lemma isPathConnected_Vu {m : ℕ} (hm : 0 < m) : IsPathConnected (Vu m) := by
  refine ⟨ι z, ι_z_mem_Vu m, fun {y} hy ↦ ?_⟩
  rcases exists_eq y with ⟨q, rfl⟩ | rfl
  · rcases mem_Vu_ι.1 hy with rfl | ⟨h1, h2⟩
    · exact JoinedIn.refl (ι_z_mem_Vu m)
    · exact joinedIn_Vu h1 h2
  · exact absurd hy (o₂_notMem_Vu m)

lemma isPathConnected_Vd {m : ℕ} (hm : 0 < m) : IsPathConnected (Vd m) := by
  rw [← image_flip_Vu]
  exact (isPathConnected_Vu hm).image continuous_flip

lemma isPathConnected_Z : IsPathConnected (ι '' ({z}ᶜ : Set (ℝ × ℝ))) := by
  have h1 : 1 < Module.rank ℝ (ℝ × ℝ) := by
    have : Module.rank ℝ (ℝ × ℝ) = 2 := by simp [one_add_one_eq_two]
    rw [this]; norm_num
  exact (isPathConnected_compl_singleton_of_one_lt_rank h1 z).image' continuousOn_ι

/-- A base point. -/
noncomputable def b₀ : DoubleOriginPlane := ι (0, 1 / 2)

lemma joined_b₀ (x : DoubleOriginPlane) : Joined x b₀ := by
  have hb : b₀ ∈ ι '' ({z}ᶜ : Set (ℝ × ℝ)) := ⟨(0, 1 / 2), by simp [z], rfl⟩
  have hu : Joined (ι z) b₀ := by
    refine (joinedIn_Vu (m := 1) (q := (0, 1 / 2)) ?_ ?_).joined
    · norm_num
    · norm_num
  rcases exists_eq x with ⟨p, rfl⟩ | rfl
  · by_cases hp : p = z
    · subst hp; exact hu
    · exact (isPathConnected_Z.joinedIn _ ⟨p, hp, rfl⟩ _ hb).joined
  · have h1 : Joined o₂ (ι (0, -(1 / 2))) := by
      have := hu.map continuous_flip
      rw [flip_z] at this
      have hne : ((0 : ℝ), (1 / 2 : ℝ)) ≠ z := by simp [z]
      rw [b₀, flip_ι hne] at this
      simpa using this
    have h2 : Joined (ι (0, -(1 / 2))) b₀ :=
      (isPathConnected_Z.joinedIn _ ⟨(0, -(1 / 2)), by simp [z], rfl⟩ _ hb).joined
    exact h1.trans h2

lemma exists_mem_Vu_ne (p : DoubleOriginPlane) {m : ℕ} (hm : 0 < m) :
    ∃ q : ℝ × ℝ, 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 / (m : ℝ) ^ 2 ∧ ι q ≠ p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlt : ∀ c : ℝ, 0 < c → c ≤ 1 / (2 * m) → (0 : ℝ) ^ 2 + c ^ 2 < 1 / (m : ℝ) ^ 2 := by
    intro c hc hc'
    have h1 : c ^ 2 ≤ (1 / (2 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ hc.le hc' 2
    have h2 : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ) ^ 2) := by field_simp; ring
    have h3 : 1 / (4 * (m : ℝ) ^ 2) < 1 / (m : ℝ) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith [sq_pos_of_pos hm'])
    nlinarith
  by_cases h : ι (0, 1 / (2 * (m : ℝ))) = p
  · refine ⟨(0, 1 / (4 * (m : ℝ))), by positivity, hlt _ (by positivity) ?_, fun h' ↦ ?_⟩
    · apply one_div_le_one_div_of_le (by positivity); linarith
    · have := ι_injective (h'.trans h.symm)
      have h5 := congrArg Prod.snd this
      simp only at h5
      field_simp at h5
      linarith
  · exact ⟨(0, 1 / (2 * (m : ℝ))), by positivity, hlt _ (by positivity) le_rfl, h⟩

lemma exists_mem_Vd_ne (p : DoubleOriginPlane) {m : ℕ} (hm : 0 < m) :
    ∃ q : ℝ × ℝ, q.2 < 0 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 / (m : ℝ) ^ 2 ∧ ι q ≠ p := by
  obtain ⟨q, h1, h2, h3⟩ := exists_mem_Vu_ne (flip p) hm
  have hq : q ≠ z := fun h ↦ by simp [h, z] at h1
  refine ⟨-q, by simpa using h1, by simpa using h2, fun h ↦ h3 ?_⟩
  rw [← h, ← flip_ι hq, flip_flip]

lemma isPreconnected_compl_singleton (p : DoubleOriginPlane) :
    IsPreconnected ({p}ᶜ : Set DoubleOriginPlane) := by
  have h1 : 1 < Module.rank ℝ (ℝ × ℝ) := by
    have : Module.rank ℝ (ℝ × ℝ) = 2 := by simp [one_add_one_eq_two]
    rw [this]; norm_num
  set T : Set (ℝ × ℝ) := {z} ∪ {a | ι a = p} with hT
  have hTc : T.Countable := by
    refine (countable_singleton z).union (Set.Subsingleton.countable ?_)
    intro a ha b hb
    exact ι_injective (ha.trans hb.symm)
  have hTz : Tᶜ ⊆ ({z}ᶜ : Set (ℝ × ℝ)) := fun a ha haz ↦ ha (Or.inl haz)
  have hApc : IsPreconnected (ι '' Tᶜ) :=
    ((hTc.isPathConnected_compl_of_one_lt_rank h1).image'
      (continuousOn_ι.mono hTz)).isConnected.isPreconnected
  have hAsub : ι '' Tᶜ ⊆ {p}ᶜ := by
    rintro _ ⟨b, hb, rfl⟩ h
    exact hb (Or.inr h)
  refine hApc.subset_closure hAsub ?_
  intro x hx
  rcases exists_eq x with ⟨b, rfl⟩ | rfl
  · by_cases hb : b = z
    · subst hb
      rw [mem_closure_iff_nhds]
      intro s hs
      obtain ⟨m, hm, hms⟩ := exists_Vu_subset hs
      obtain ⟨q, h1, h2, h3⟩ := exists_mem_Vu_ne p hm
      have hqz : q ≠ z := fun h ↦ by simp [h, z] at h1
      refine ⟨ι q, hms (ι_mem_Vu_of h2 h1), q, ?_, rfl⟩
      rintro (h | h)
      · exact hqz h
      · exact h3 h
    · refine subset_closure ⟨b, ?_, rfl⟩
      rintro (h | h)
      · exact hb h
      · exact hx h
  · rw [mem_closure_iff_nhds]
    intro s hs
    obtain ⟨m, hm, hms⟩ := exists_Vd_subset hs
    obtain ⟨q, h1, h2, h3⟩ := exists_mem_Vd_ne p hm
    have hqz : q ≠ z := fun h ↦ by simp [h, z] at h1
    refine ⟨ι q, hms (ι_mem_Vd_of h2 h1), q, ?_, rfl⟩
    rintro (h | h)
    · exact hqz h
    · exact h3 h

lemma isClosed_image_ι {R : Set (ℝ × ℝ)} (hR : IsClosed R)
    (hc : ∃ ε > 0, ∀ q, dist q z < ε → q.2 < 0 → q ∉ R) : IsClosed (ι '' R) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  refine ⟨fun p hp hpR ↦ ?_, fun hz ↦ ?_, fun _ ↦ ?_⟩
  · have hpR' : p ∈ Rᶜ := fun h ↦ hpR ⟨p, h, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hR.isOpen_compl p hpR'
    exact ⟨ε, hε, fun q _ hq h ↦ by
      obtain ⟨q', hq', hq'q⟩ := h
      obtain rfl := ι_injective hq'q
      exact hball (Metric.mem_ball.2 hq) hq'⟩
  · have hzR : z ∈ Rᶜ := fun h ↦ hz ⟨z, h, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hR.isOpen_compl z hzR
    obtain ⟨n, hn, hn'⟩ := exists_radius hε
    refine ⟨n, hn, fun q h1 _ h ↦ ?_⟩
    obtain ⟨q', hq', hq'q⟩ := h
    obtain rfl := ι_injective hq'q
    exact hball (Metric.mem_ball.2 (hn' _ h1)) hq'
  · obtain ⟨ε, hε, h⟩ := hc
    obtain ⟨n, hn, hn'⟩ := exists_radius hε
    refine ⟨n, hn, fun q h1 h2 hq ↦ ?_⟩
    obtain ⟨q', hq', hq'q⟩ := hq
    obtain rfl := ι_injective hq'q
    exact h _ (hn' _ h1) h2 hq'

lemma regularOpen_aux {R : Set (ℝ × ℝ)} {O : Set DoubleOriginPlane} (hO : IsOpen O)
    (hC : IsClosed (ι '' R)) (hOC : O ⊆ ι '' R) (hz : z ∈ R → ι z ∈ O)
    (hint : ∀ q, q ∈ interior R → ι q ∈ O) : interior (closure O) = O := by
  refine le_antisymm ?_ (interior_maximal subset_closure hO)
  set V := interior (closure O) with hV
  have hVo : IsOpen V := isOpen_interior
  have hVC : V ⊆ ι '' R := fun x hx ↦
    (closure_minimal hOC hC) (interior_subset hx)
  intro x hx
  obtain ⟨q, hqR, rfl⟩ := hVC hx
  by_cases hq : q = z
  · subst hq; exact hz hqR
  · obtain ⟨ε, hε, h⟩ := (isOpen_iff.1 hVo).1 q hq hx
    apply hint
    refine mem_interior.2 ⟨Metric.ball q (min ε (dist q z)), fun q' hq' ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (lt_min hε (dist_pos.2 hq))⟩
    have hd := Metric.mem_ball.1 hq'
    have hq'z : q' ≠ z := by
      rintro rfl
      rw [dist_comm] at hd
      exact absurd (lt_of_lt_of_le hd (min_le_right _ _)) (lt_irrefl _)
    obtain ⟨q'', hq'', hq''e⟩ := hVC (h q' hq'z (lt_of_lt_of_le hd (min_le_left _ _)))
    obtain rfl := ι_injective hq''e
    exact hq''

/-- Regular open neighborhoods of ordinary points. -/
lemma regular_ball {a : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hrz : r < dist a z) :
    interior (closure (ι '' Metric.ball a r)) = ι '' Metric.ball a r := by
  have hzb : z ∉ Metric.closedBall a r := fun h ↦ by
    have := Metric.mem_closedBall.1 h
    rw [dist_comm] at this
    linarith
  refine regularOpen_aux (R := Metric.closedBall a r) ?_ ?_ ?_ (fun h ↦ absurd h hzb) ?_
  · exact isOpen_image_ι Metric.isOpen_ball fun h ↦ hzb (Metric.ball_subset_closedBall h)
  · refine isClosed_image_ι Metric.isClosed_closedBall ⟨dist a z - r, by linarith,
      fun q hq _ h ↦ ?_⟩
    have h1 := Metric.mem_closedBall.1 h
    have := dist_triangle a q z
    rw [dist_comm a q] at this
    linarith
  · exact image_mono Metric.ball_subset_closedBall
  · intro q hq
    rw [interior_closedBall _ hr.ne'] at hq
    exact ⟨q, hq, rfl⟩

/-- The open rectangle `(-s, s) × (0, s)`. -/
def Qup (s : ℝ) : Set (ℝ × ℝ) := Ioo (-s) s ×ˢ Ioo 0 s

/-- The closed rectangle `[-s, s] × [0, s]`. -/
def Rup (s : ℝ) : Set (ℝ × ℝ) := Icc (-s) s ×ˢ Icc 0 s

/-- A regular open neighborhood of the origin. -/
def Oup (s : ℝ) : Set DoubleOriginPlane := insert (ι z) (ι '' Qup s)

lemma isOpen_Qup (s : ℝ) : IsOpen (Qup s) := isOpen_Ioo.prod isOpen_Ioo

lemma isClosed_Rup (s : ℝ) : IsClosed (Rup s) := isClosed_Icc.prod isClosed_Icc

lemma interior_Rup {s : ℝ} : interior (Rup s) = Qup s := by
  rw [Rup, Qup, interior_prod_eq, interior_Icc, interior_Icc]

lemma z_mem_Rup {s : ℝ} (hs : 0 < s) : z ∈ Rup s := by
  simp [Rup, z, hs.le]

lemma z_notMem_Qup (s : ℝ) : z ∉ Qup s := fun h ↦ by simp [Qup, z] at h

lemma mem_Qup_of {s : ℝ} (hs : 0 < s) {q : ℝ × ℝ} (h1 : q.1 ^ 2 + q.2 ^ 2 < s ^ 2)
    (h2 : 0 < q.2) : q ∈ Qup s := by
  have h3 : q.1 ^ 2 < s ^ 2 := by nlinarith [sq_nonneg q.2]
  have h4 : q.2 ^ 2 < s ^ 2 := by nlinarith [sq_nonneg q.1]
  have h5 := abs_lt_of_sq_lt_sq h3 hs.le
  have h6 := abs_lt_of_sq_lt_sq h4 hs.le
  exact ⟨abs_lt.1 h5, h2, (abs_lt.1 h6).2⟩

lemma isOpen_Oup {s : ℝ} (hs : 0 < s) : IsOpen (Oup s) := by
  rw [isOpen_iff]
  refine ⟨fun p hp hpO ↦ ?_, fun _ ↦ ?_, fun h ↦ ?_⟩
  · rcases hpO with h | ⟨p', hp', hp'e⟩
    · exact absurd (ι_injective h) hp
    · obtain rfl := ι_injective hp'e
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Qup s) _ hp'
      exact ⟨ε, hε, fun q _ hq ↦ .inr ⟨q, hball (Metric.mem_ball.2 hq), rfl⟩⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hs
    refine ⟨N + 1, Nat.succ_pos _, fun q h1 h2 ↦ .inr ⟨q, mem_Qup_of hs ?_ h2, rfl⟩⟩
    have h4 : 1 / ((N + 1 : ℕ) : ℝ) < s := by simpa using hN
    have h5 : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 < s ^ 2 := by
      rw [← one_div_pow]; exact pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
    exact h1.trans h5
  · rcases h with h | ⟨p', hp', hp'e⟩
    · exact absurd h.symm (ι_ne_o₂ _)
    · exact absurd hp'e (ι_ne_o₂ _)

lemma regular_Oup {s : ℝ} (hs : 0 < s) : interior (closure (Oup s)) = Oup s := by
  refine regularOpen_aux (R := Rup s) (isOpen_Oup hs) ?_ ?_ (fun _ ↦ .inl rfl) ?_
  · refine isClosed_image_ι (isClosed_Rup s) ⟨1, one_pos, fun q _ h2 hq ↦ ?_⟩
    have := hq.2.1
    linarith
  · rintro _ (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨z, z_mem_Rup hs, rfl⟩
    · exact ⟨q, interior_subset (interior_Rup (s := s) ▸ hq), rfl⟩
  · intro q hq
    rw [interior_Rup] at hq
    exact .inr ⟨q, hq, rfl⟩

/-- The homeomorphism `flip`. -/
noncomputable def flipHomeo : DoubleOriginPlane ≃ₜ DoubleOriginPlane where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  continuous_toFun := continuous_flip
  continuous_invFun := continuous_flip

lemma regular_flip_Oup {s : ℝ} (hs : 0 < s) :
    interior (closure (flip '' Oup s)) = flip '' Oup s := by
  have h1 : flip '' closure (Oup s) = closure (flip '' Oup s) := flipHomeo.image_closure (Oup s)
  have h2 : flip '' interior (closure (Oup s)) = interior (flip '' closure (Oup s)) :=
    flipHomeo.image_interior _
  rw [← h1, ← h2, regular_Oup hs]

lemma exists_Oup_subset {u : Set DoubleOriginPlane} (hu : u ∈ 𝓝 (ι z)) :
    ∃ s : ℝ, 0 < s ∧ Oup s ⊆ u := by
  obtain ⟨m, hm, hmu⟩ := exists_Vu_subset hu
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (2 * m), by positivity, ?_⟩
  rintro _ (rfl | ⟨q, hq, rfl⟩)
  · exact hmu (ι_z_mem_Vu m)
  · refine hmu (ι_mem_Vu_of ?_ hq.2.1)
    have h1 : q.1 ^ 2 < (1 / (2 * (m : ℝ))) ^ 2 := sq_lt_sq' hq.1.1 hq.1.2
    have h2 : q.2 ^ 2 < (1 / (2 * (m : ℝ))) ^ 2 := sq_lt_sq' (by linarith [hq.2.1, hq.2.2]) hq.2.2
    have h3 : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ) ^ 2) := by field_simp; ring
    have h4 : 1 / (4 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) < 1 / (m : ℝ) ^ 2 := by
      have : 1 / (4 * (m : ℝ) ^ 2) + 1 / (4 * (m : ℝ) ^ 2) = 1 / (2 * (m : ℝ) ^ 2) := by
        field_simp; ring
      rw [this]
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [sq_pos_of_pos hm']
    linarith

open scoped Classical in
/-- A radius for the reply at an ordinary point. -/
noncomputable def rad (x : DoubleOriginPlane) (U : Set DoubleOriginPlane) : ℝ :=
  if h : ∃ r : ℝ, 0 < r ∧ r < dist (π x) z ∧ ι '' Metric.closedBall (π x) r ⊆ U then
    Classical.choose h else 0

lemma rad_spec {a : ℝ × ℝ} (ha : a ≠ z) {U : Set DoubleOriginPlane} (hU : IsOpen U)
    (hx : ι a ∈ U) :
    0 < rad (ι a) U ∧ rad (ι a) U < dist a z ∧
      ι '' Metric.closedBall a (rad (ι a) U) ⊆ U := by
  have h : ∃ r : ℝ, 0 < r ∧ r < dist (π (ι a)) z ∧
      ι '' Metric.closedBall (π (ι a)) r ⊆ U := by
    obtain ⟨ε, hε, h⟩ := (isOpen_iff.1 hU).1 a ha hx
    have hd : 0 < dist a z := dist_pos.2 ha
    refine ⟨min (ε / 2) (dist a z / 2), lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by simp only [π_ι]; linarith), ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    have hb' := Metric.mem_closedBall.1 hb
    have hbz : b ≠ z := by
      rintro rfl
      rw [dist_comm] at hb'
      have := le_trans hb' (min_le_right _ _)
      simp only [π_ι] at this
      linarith
    exact h b hbz (lt_of_le_of_lt hb' (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  have := Classical.choose_spec h
  simp only [π_ι] at this
  rw [rad, dif_pos h]
  exact this

open scoped Classical in
/-- The strategy of the second player. -/
noncomputable def Sx (x : DoubleOriginPlane) (U : Set DoubleOriginPlane) : Set DoubleOriginPlane :=
  if x = ι z then U ∩ Vu 1 else if x = o₂ then U ∩ Vd 1 else
    ι '' Metric.ball (π x) (rad x U)

lemma Sx_z (U : Set DoubleOriginPlane) : Sx (ι z) U = U ∩ Vu 1 := by simp [Sx]

lemma Sx_o₂ (U : Set DoubleOriginPlane) : Sx o₂ U = U ∩ Vd 1 := by
  simp [Sx, (ι_ne_o₂ z).symm]

lemma Sx_ι {a : ℝ × ℝ} (ha : a ≠ z) (U : Set DoubleOriginPlane) :
    Sx (ι a) U = ι '' Metric.ball a (rad (ι a) U) := by
  have : ι a ≠ ι z := fun h ↦ ha (ι_injective h)
  simp [Sx, this, ι_ne_o₂]

lemma Sx_spec {x : DoubleOriginPlane} {U : Set DoubleOriginPlane} (hU : IsOpen U) (hx : x ∈ U) :
    IsOpen (Sx x U) ∧ x ∈ Sx x U ∧ Sx x U ⊆ U := by
  rcases exists_eq x with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = z
    · subst ha
      rw [Sx_z]
      exact ⟨hU.inter (isOpen_Vu one_pos), ⟨hx, ι_z_mem_Vu 1⟩, inter_subset_left⟩
    · obtain ⟨h1, h2, h3⟩ := rad_spec ha hU hx
      rw [Sx_ι ha]
      refine ⟨isOpen_image_ι Metric.isOpen_ball fun h ↦ ?_,
        ⟨a, Metric.mem_ball_self h1, rfl⟩, (image_mono Metric.ball_subset_closedBall).trans h3⟩
      have := Metric.mem_ball.1 h
      rw [dist_comm] at this
      linarith
  · rw [Sx_o₂]
    exact ⟨hU.inter (isOpen_Vd one_pos), ⟨hx, o₂_mem_Vd 1⟩, inter_subset_left⟩

/-- S000066 has P000003. -/
@[pibase_trait]
theorem t2Space : T2Space DoubleOriginPlane := by
  rw [t2Space_iff]
  intro x y hxy
  by_cases hπ : π x = π y
  · rcases exists_eq x with ⟨p, rfl⟩ | rfl <;> rcases exists_eq y with ⟨q, rfl⟩ | rfl
    · exact absurd (congrArg ι hπ) hxy
    · have hp : p = z := by simpa using hπ
      subst hp
      exact ⟨Vu 1, Vd 1, isOpen_Vu one_pos, isOpen_Vd one_pos, ι_z_mem_Vu 1, o₂_mem_Vd 1,
        disjoint_Vu_Vd 1 1⟩
    · have hq : q = z := by simpa using hπ.symm
      subst hq
      exact ⟨Vd 1, Vu 1, isOpen_Vd one_pos, isOpen_Vu one_pos, o₂_mem_Vd 1, ι_z_mem_Vu 1,
        (disjoint_Vu_Vd 1 1).symm⟩
    · exact absurd rfl hxy
  · obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation hπ
    exact ⟨π ⁻¹' u, π ⁻¹' v, hu.preimage continuous_π, hv.preimage continuous_π, hxu, hyv,
      huv.preimage π⟩


/-- S000066 has P000004 false. -/
@[pibase_trait]
theorem not_t25Space : ¬T25Space DoubleOriginPlane := by
  intro h
  obtain ⟨u, hu, v, hv, huv⟩ := exists_nhds_disjoint_closure (ι_ne_o₂ z)
  obtain ⟨n, hn, hnu⟩ := exists_Vu_subset hu
  obtain ⟨m, hm, hmv⟩ := exists_Vd_subset hv
  have hN : 0 < max n m := lt_max_of_lt_left hn
  have h1 : ι (1 / (2 * ((max n m : ℕ) : ℝ)), 0) ∈ closure u :=
    closure_mono ((Vu_anti hn (le_max_left _ _)).trans hnu) (mem_closure_Vu hN)
  have h2 : ι (1 / (2 * ((max n m : ℕ) : ℝ)), 0) ∈ closure v :=
    closure_mono ((Vd_anti hm (le_max_right _ _)).trans hmv) (mem_closure_Vd hN)
  exact disjoint_left.1 huv h1 h2


/-- S000066 has P000010. -/
@[pibase_trait]
theorem semiregularSpace : SemiregularSpace DoubleOriginPlane := by
  let B : Set (Set DoubleOriginPlane) :=
    {O | ∃ a r, a ≠ z ∧ 0 < r ∧ r < dist a z ∧ O = ι '' Metric.ball a r} ∪
      {O | ∃ s : ℝ, 0 < s ∧ O = Oup s} ∪ {O | ∃ s : ℝ, 0 < s ∧ O = flip '' Oup s}
  refine ⟨⟨B, ?_, ?_⟩⟩
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro O ((⟨a, r, ha, hr, hrz, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
      · refine isOpen_image_ι Metric.isOpen_ball fun h ↦ ?_
        have := Metric.mem_ball.1 h
        rw [dist_comm] at this
        linarith
      · exact isOpen_Oup hs
      · exact flipHomeo.isOpenMap _ (isOpen_Oup hs)
    · intro x u hx hu
      rcases exists_eq x with ⟨a, rfl⟩ | rfl
      · by_cases ha : a = z
        · subst ha
          obtain ⟨s, hs, hsu⟩ := exists_Oup_subset (hu.mem_nhds hx)
          exact ⟨Oup s, .inl (.inr ⟨s, hs, rfl⟩), .inl rfl, hsu⟩
        · obtain ⟨ε, hε, h⟩ := (isOpen_iff.1 hu).1 a ha hx
          have hd : 0 < dist a z := dist_pos.2 ha
          have hr : 0 < min (ε / 2) (dist a z / 2) := lt_min (by positivity) (by positivity)
          refine ⟨ι '' Metric.ball a (min (ε / 2) (dist a z / 2)),
            .inl (.inl ⟨a, _, ha, hr, ?_, rfl⟩), ⟨a, Metric.mem_ball_self hr, rfl⟩, ?_⟩
          · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
          · rintro _ ⟨b, hb, rfl⟩
            have hb' := Metric.mem_ball.1 hb
            have hbz : b ≠ z := by
              rintro rfl
              rw [dist_comm] at hb'
              have := lt_of_lt_of_le hb' (min_le_right _ _)
              linarith
            exact h b hbz (lt_of_lt_of_le hb' ((min_le_left _ _).trans (by linarith)))
      · have hu' : IsOpen (flip ⁻¹' u) := hu.preimage continuous_flip
        have hz : ι z ∈ flip ⁻¹' u := by
          show flip (ι z) ∈ u
          rw [flip_z]; exact hx
        obtain ⟨s, hs, hsu⟩ := exists_Oup_subset (hu'.mem_nhds hz)
        exact ⟨flip '' Oup s, .inr ⟨s, hs, rfl⟩, ⟨ι z, .inl rfl, flip_z⟩, image_subset_iff.2 hsu⟩
  · rintro O ((⟨a, r, ha, hr, hrz, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact regular_ball hr hrz
    · exact regular_Oup hs
    · exact regular_flip_Oup hs


/-- S000066 has P000017. -/
@[pibase_trait]
theorem sigmaCompactSpace : SigmaCompactSpace DoubleOriginPlane := by
  refine ⟨⟨fun n ↦ Nat.casesOn n {ι z, o₂}
    (fun m ↦ ι '' {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ ‖p‖ ∧ ‖p‖ ≤ (m : ℝ) + 1}), ?_, ?_⟩⟩
  · intro n
    cases n with
    | zero => exact ((finite_singleton _).insert _).isCompact
    | succ m =>
      refine IsCompact.image_of_continuousOn ?_ (continuousOn_ι.mono ?_)
      · have : {p : ℝ × ℝ | 1 / ((m : ℝ) + 1) ≤ ‖p‖ ∧ ‖p‖ ≤ (m : ℝ) + 1} =
            Metric.closedBall 0 ((m : ℝ) + 1) ∩ {p | 1 / ((m : ℝ) + 1) ≤ ‖p‖} := by
          ext p; simp [and_comm]
        rw [this]
        exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
      · rintro p ⟨h1, -⟩ h
        have : p = z := h
        subst this
        have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have h0 : ‖z‖ = 0 := by simp [z]
        rw [h0] at h1
        linarith
  · refine eq_univ_of_forall fun x ↦ ?_
    rw [mem_iUnion]
    rcases exists_eq x with ⟨p, rfl⟩ | rfl
    · by_cases hp : p = z
      · subst hp; exact ⟨0, .inl rfl⟩
      · have hpos : 0 < ‖p‖ := norm_pos_iff.2 (fun h ↦ hp (by rw [h]; rfl))
        obtain ⟨m, hm⟩ := exists_nat_ge (max ‖p‖ (1 / ‖p‖))
        refine ⟨m + 1, p, ⟨?_, ?_⟩, rfl⟩
        · have h1 : 1 / ‖p‖ ≤ (m : ℝ) + 1 := by
            linarith [le_max_right ‖p‖ (1 / ‖p‖)]
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hpos] at h1
          nlinarith
        · linarith [le_max_left ‖p‖ (1 / ‖p‖)]
    · exact ⟨0, .inr rfl⟩


/-- S000066 has P000022 false. -/
@[pibase_trait]
theorem not_pseudocompactSpace : ¬PseudocompactSpace DoubleOriginPlane := by
  intro h
  obtain ⟨C, hC⟩ := h.bounded ⟨fun x ↦ (π x).1, continuous_fst.comp continuous_π⟩
  have := hC (ι (|C| + 1, 0))
  simp only [ContinuousMap.coe_mk, π_ι] at this
  have h1 := le_abs_self C
  have h2 := abs_nonneg C
  have h3 : |C| + 1 ≤ |(|C| + 1)| := le_abs_self _
  linarith


/-- S000066 has P000038. -/
@[pibase_trait]
theorem injectivelyPathConnectedSpace : InjectivelyPathConnectedSpace DoubleOriginPlane := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ⟩ := (joined_b₀ x).trans (joined_b₀ y).symm
  obtain ⟨β, hβ, -⟩ := @exists_arc_of_path _ _ t2Space _ _ γ hxy
  exact ⟨β, hβ.injective⟩


/-- S000066 has P000042. -/
@[pibase_trait]
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace DoubleOriginPlane := by
  refine ⟨fun x ↦ ?_⟩
  rw [hasBasis_self]
  intro t ht
  rcases exists_eq x with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = z
    · subst ha
      obtain ⟨m, hm, hmt⟩ := exists_Vu_subset ht
      exact ⟨Vu m, (isOpen_Vu hm).mem_nhds (ι_z_mem_Vu m), isPathConnected_Vu hm, hmt⟩
    · obtain ⟨r, hr, hrz, h⟩ := exists_nhds_ordinary ha ht
      have hsub : Metric.ball a r ⊆ ({z}ᶜ : Set (ℝ × ℝ)) := fun b hb hbz ↦ by
        have hbz' : b = z := hbz
        subst hbz'
        have := Metric.mem_ball.1 hb
        rw [dist_comm] at this
        linarith
      have hopen : IsOpen (ι '' Metric.ball a r) :=
        isOpen_image_ι Metric.isOpen_ball fun hz ↦ hsub hz rfl
      refine ⟨_, hopen.mem_nhds ⟨a, Metric.mem_ball_self hr, rfl⟩, ?_, ?_⟩
      · exact ((convex_ball a r).isPathConnected ⟨a, Metric.mem_ball_self hr⟩).image'
          (continuousOn_ι.mono hsub)
      · rintro _ ⟨b, hb, rfl⟩
        exact h b (hsub hb) (Metric.mem_ball.1 hb)
  · obtain ⟨m, hm, hmt⟩ := exists_Vd_subset ht
    exact ⟨Vd m, (isOpen_Vd hm).mem_nhds (o₂_mem_Vd m), isPathConnected_Vd hm, hmt⟩


/-- S000066 has P000068 false. -/
@[pibase_trait]
theorem not_rothbergerSpace : ¬RothbergerSpace DoubleOriginPlane := by
  exact not_rothbergerSpace_of_surjective ⟨fun x ↦ (π x).1, continuous_fst.comp continuous_π⟩
    fun a ↦ ⟨ι (a, 0), rfl⟩


/-- S000066 has P000082. -/
@[pibase_trait]
theorem locallyMetrizableSpace : LocallyMetrizableSpace DoubleOriginPlane := by
  refine ⟨fun x ↦ ?_⟩
  rcases exists_eq x with ⟨p, rfl⟩ | rfl
  · by_cases hp : p = z
    · subst hp
      refine ⟨Vu 1, (isOpen_Vu one_pos).mem_nhds (ι_z_mem_Vu 1), ?_⟩
      refine (isEmbedding_π_restrict ?_ ?_).metrizableSpace
      · intro x hx y hy hxy
        rcases exists_eq x with ⟨a, rfl⟩ | rfl
        · rcases exists_eq y with ⟨b, rfl⟩ | rfl
          · exact congrArg ι hxy
          · exact absurd hy (o₂_notMem_Vu 1)
        · exact absurd hx (o₂_notMem_Vu 1)
      · intro x hx O hO
        rcases exists_eq x with ⟨a, rfl⟩ | rfl
        · by_cases ha : a = z
          · subst ha
            obtain ⟨m, hm, hmO⟩ := exists_Vu_subset hO
            obtain ⟨r, hr, hr'⟩ := exists_dist_small hm
            refine ⟨Metric.ball z r, Metric.ball_mem_nhds _ hr, fun y hy hyW ↦ ?_⟩
            rcases exists_eq y with ⟨b, rfl⟩ | rfl
            · rcases mem_Vu_ι.1 hy with rfl | h
              · exact hmO (ι_z_mem_Vu m)
              · exact hmO (ι_mem_Vu_of (hr' b (Metric.mem_ball.1 hyW)) h.2)
            · exact absurd hy (o₂_notMem_Vu 1)
          · obtain ⟨r, hr, hrz, h⟩ := exists_nhds_ordinary ha hO
            refine ⟨Metric.ball a r, Metric.ball_mem_nhds _ hr, fun y hy hyW ↦ ?_⟩
            rcases exists_eq y with ⟨b, rfl⟩ | rfl
            · have hb : b ≠ z := by
                rintro rfl
                have := Metric.mem_ball.1 hyW
                rw [dist_comm] at this
                simp only [π_ι] at this
                linarith
              exact h b hb (Metric.mem_ball.1 hyW)
            · exact absurd hy (o₂_notMem_Vu 1)
        · exact absurd hx (o₂_notMem_Vu 1)
    · have hZ : IsOpen (ι '' ({z}ᶜ : Set (ℝ × ℝ))) := isOpen_image_ι isOpen_compl_singleton
        (fun h ↦ h rfl)
      refine ⟨_, hZ.mem_nhds ⟨p, hp, rfl⟩, ?_⟩
      refine (isEmbedding_π_restrict ?_ ?_).metrizableSpace
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        exact congrArg ι hab
      · rintro _ ⟨a, ha, rfl⟩ O hO
        obtain ⟨r, hr, hrz, h⟩ := exists_nhds_ordinary ha hO
        refine ⟨Metric.ball a r, Metric.ball_mem_nhds _ hr, ?_⟩
        rintro _ ⟨b, hb, rfl⟩ hyW
        exact h b hb (Metric.mem_ball.1 hyW)
  · refine ⟨Vd 1, (isOpen_Vd one_pos).mem_nhds (o₂_mem_Vd 1), ?_⟩
    refine (isEmbedding_π_restrict ?_ ?_).metrizableSpace
    · intro x hx y hy hxy
      rcases exists_eq x with ⟨a, rfl⟩ | rfl
      · rcases exists_eq y with ⟨b, rfl⟩ | rfl
        · exact congrArg ι hxy
        · have ha : a = z := hxy
          subst ha
          exact absurd hx (ι_z_notMem_Vd 1)
      · rcases exists_eq y with ⟨b, rfl⟩ | rfl
        · have hb : b = z := hxy.symm
          subst hb
          exact absurd hy (ι_z_notMem_Vd 1)
        · rfl
    · intro x hx O hO
      rcases exists_eq x with ⟨a, rfl⟩ | rfl
      · have ha : a ≠ z := by
          rintro rfl
          exact ι_z_notMem_Vd 1 hx
        obtain ⟨r, hr, hrz, h⟩ := exists_nhds_ordinary ha hO
        refine ⟨Metric.ball a r, Metric.ball_mem_nhds _ hr, fun y hy hyW ↦ ?_⟩
        rcases exists_eq y with ⟨b, rfl⟩ | rfl
        · have hb : b ≠ z := by
            rintro rfl
            exact ι_z_notMem_Vd 1 hy
          exact h b hb (Metric.mem_ball.1 hyW)
        · have := Metric.mem_ball.1 hyW
          rw [dist_comm] at this
          simp only [π_o₂] at this
          linarith
      · obtain ⟨m, hm, hmO⟩ := exists_Vd_subset hO
        obtain ⟨r, hr, hr'⟩ := exists_dist_small hm
        refine ⟨Metric.ball z r, Metric.ball_mem_nhds _ hr, fun y hy hyW ↦ ?_⟩
        rcases exists_eq y with ⟨b, rfl⟩ | rfl
        · exact hmO (ι_mem_Vd_of (hr' b (Metric.mem_ball.1 hyW)) (mem_Vd_ι.1 hy).2)
        · exact hmO (o₂_mem_Vd m)


/-- S000066 has P000089 false. -/
@[pibase_trait]
theorem not_fixedPointProperty : ¬FixedPointProperty DoubleOriginPlane := by
  intro h
  obtain ⟨x, hx⟩ := h.exists_fixed ⟨flip, continuous_flip⟩
  change flip x = x at hx
  rcases exists_eq x with ⟨p, rfl⟩ | rfl
  · by_cases hp : p = z
    · subst hp
      rw [flip_z] at hx
      exact ι_ne_o₂ _ hx.symm
    · rw [flip_ι hp] at hx
      have := ι_injective hx
      apply hp
      have h1 := congrArg Prod.fst this
      have h2 := congrArg Prod.snd this
      simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2
      ext <;> linarith
  · rw [flip_o₂] at hx
    exact ι_ne_o₂ _ hx


/-- S000066 has P000110. -/
@[pibase_trait]
theorem developableSpace : DevelopableSpace DoubleOriginPlane := by
  refine developableSpace_of_forall_exists Un (fun n x ↦ ?_) (fun n x ↦ ?_) fun x t ht ↦ ?_
  · rcases exists_eq x with ⟨p, rfl⟩ | rfl
    · by_cases hp : p = z
      · subst hp; rw [Un_z]; exact isOpen_Vu (Nat.succ_pos n)
      · rw [Un_ι hp]
        exact isOpen_image_ι (Metric.isOpen_ball.sdiff isClosed_singleton) (fun h ↦ h.2 rfl)
    · rw [Un_o₂]; exact isOpen_Vd (Nat.succ_pos n)
  · rcases exists_eq x with ⟨p, rfl⟩ | rfl
    · by_cases hp : p = z
      · subst hp; rw [Un_z]; exact ι_z_mem_Vu _
      · rw [Un_ι hp]; exact ⟨p, ⟨Metric.mem_ball_self (by positivity), hp⟩, rfl⟩
    · rw [Un_o₂]; exact o₂_mem_Vd _
  · rcases exists_eq x with ⟨p, rfl⟩ | rfl
    · by_cases hp : p = z
      · subst hp
        obtain ⟨m, hm, hmt⟩ := exists_Vu_subset ht
        refine ⟨m, fun y hy ↦ ?_⟩
        rcases exists_eq y with ⟨q, rfl⟩ | rfl
        · by_cases hq : q = z
          · subst hq; rw [Un_z]; exact (Vu_anti hm (Nat.le_succ m)).trans hmt
          · rw [Un_ι hq] at hy
            obtain ⟨q', ⟨-, hq'⟩, hq'e⟩ := hy
            exact absurd (ι_injective hq'e) hq'
        · rw [Un_o₂] at hy
          exact absurd hy (ι_z_notMem_Vd _)
      · obtain ⟨O, hOt, hO, hxO⟩ := mem_nhds_iff.1 ht
        obtain ⟨ε, hε, hball⟩ := (isOpen_iff.1 hO).1 p hp hxO
        obtain ⟨N, hN⟩ := exists_not_mem_Vu hp
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
        refine ⟨max N M, fun y hy ↦ ?_⟩
        rcases exists_eq y with ⟨q, rfl⟩ | rfl
        · by_cases hq : q = z
          · subst hq
            rw [Un_z] at hy
            rcases mem_Vu_ι.1 hy with h | h
            · exact absurd h hp
            · exact absurd h.1 (hN (max N M) (le_max_left _ _))
          · rw [Un_ι hq] at hy ⊢
            obtain ⟨p', ⟨hp1, -⟩, hp'e⟩ := hy
            obtain rfl := ι_injective hp'e
            rintro w ⟨q', ⟨hq1, hq2⟩, rfl⟩
            refine hOt (hball q' hq2 ?_)
            have h1 : (1 : ℝ) / (((max N M : ℕ) : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
              apply one_div_le_one_div_of_le (by positivity)
              have : (M : ℝ) ≤ ((max N M : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
              linarith
            have h2 := Metric.mem_ball.1 hp1
            have h3 := Metric.mem_ball.1 hq1
            calc dist q' p' ≤ dist q' q + dist q p' := dist_triangle _ _ _
              _ < ε := by linarith [dist_comm q p']
        · rw [Un_o₂] at hy
          exact absurd (mem_Vd_ι.1 hy).1 (hN (max N M) (le_max_left _ _))
    · obtain ⟨m, hm, hmt⟩ := exists_Vd_subset ht
      refine ⟨m, fun y hy ↦ ?_⟩
      rcases exists_eq y with ⟨q, rfl⟩ | rfl
      · by_cases hq : q = z
        · subst hq
          rw [Un_z] at hy
          exact absurd hy (o₂_notMem_Vu _)
        · rw [Un_ι hq] at hy
          obtain ⟨q', -, hq'e⟩ := hy
          exact absurd hq'e (ι_ne_o₂ _)
      · rw [Un_o₂]; exact (Vd_anti hm (Nat.le_succ m)).trans hmt


/-- S000066 has P000204 false. -/
@[pibase_trait]
theorem not_hasCutPoint : ¬HasCutPoint DoubleOriginPlane := by
  intro h
  obtain ⟨p, hp⟩ := h.exists_cutPoint
  exact hp (isPreconnected_compl_singleton p)


/-- S000066 has P000206. -/
@[pibase_trait]
theorem stronglyChoquetSpace : StronglyChoquetSpace DoubleOriginPlane := by
  have := t2Space
  refine ⟨⟨fun n h ↦ Sx (h (Fin.last n)).1 (h (Fin.last n)).2,
    fun n h hU hx ↦ Sx_spec hU hx, ?_⟩⟩
  intro m hm hsub
  set x : ℕ → DoubleOriginPlane := fun n ↦ (m n).1 with hxdef
  set U : ℕ → Set DoubleOriginPlane := fun n ↦ (m n).2 with hUdef
  have hUo : ∀ n, IsOpen (U n) := fun n ↦ (hm n).1
  have hxU : ∀ n, x n ∈ U n := fun n ↦ (hm n).2
  have hsub' : ∀ n, U (n + 1) ⊆ Sx (x n) (U n) := fun n ↦ by simpa using hsub n
  have anti : Antitone U := antitone_nat_of_succ_le fun n ↦
    (hsub' n).trans (Sx_spec (hUo n) (hxU n)).2.2
  by_cases hord : ∃ N a, a ≠ z ∧ x N = ι a
  · obtain ⟨N, a₀, ha₀, hN⟩ := hord
    have hall : ∀ k, ∃ a, a ≠ z ∧ x (N + k) = ι a := by
      intro k
      induction k with
      | zero => exact ⟨a₀, ha₀, hN⟩
      | succ k ih =>
        obtain ⟨a, ha, hxa⟩ := ih
        have h1 : x (N + k + 1) ∈ Sx (x (N + k)) (U (N + k)) := hsub' (N + k) (hxU (N + k + 1))
        have hxa' : ι a ∈ U (N + k) := hxa ▸ hxU (N + k)
        obtain ⟨-, hr, -⟩ := rad_spec ha (hUo (N + k)) hxa'
        rw [hxa, Sx_ι ha] at h1
        obtain ⟨b, hb, hbe⟩ := h1
        have hbz : b ≠ z := by
          rintro rfl
          have := Metric.mem_ball.1 hb
          rw [dist_comm] at this
          linarith
        exact ⟨b, hbz, hbe.symm⟩
    choose a ha hxa using hall
    have hxa' : ∀ k, ι (a k) ∈ U (N + k) := fun k ↦ (hxa k) ▸ hxU (N + k)
    have hspec := fun k ↦ rad_spec (ha k) (hUo (N + k)) (hxa' k)
    set F : ℕ → Set DoubleOriginPlane := fun k ↦
      ι '' Metric.closedBall (a k) (rad (ι (a k)) (U (N + k))) with hF
    have hFU : ∀ k, F k ⊆ U (N + k) := fun k ↦ (hspec k).2.2
    have hFs : ∀ k, F (k + 1) ⊆ F k := by
      intro k y hy
      have h1 : y ∈ Sx (x (N + k)) (U (N + k)) := hsub' (N + k) (hFU (k + 1) hy)
      rw [hxa k, Sx_ι (ha k)] at h1
      obtain ⟨b, hb, rfl⟩ := h1
      exact ⟨b, Metric.ball_subset_closedBall hb, rfl⟩
    have hFc : ∀ k, IsCompact (F k) := fun k ↦
      (isCompact_closedBall _ _).image_of_continuousOn (continuousOn_ι.mono fun b hb hbz ↦ by
        have hbz' : b = z := hbz
        subst hbz'
        have h1 := Metric.mem_closedBall.1 hb
        have h2 := (hspec k).2.1
        rw [dist_comm] at h1
        linarith)
    have hFn : ∀ k, (F k).Nonempty := fun k ↦
      ⟨ι (a k), a k, Metric.mem_closedBall_self (hspec k).1.le, rfl⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hFs hFn
      (hFc 0) fun k ↦ (hFc k).isClosed
    exact ⟨y, mem_iInter.2 fun n ↦ anti (Nat.le_add_left n N) (hFU n (mem_iInter.1 hy n))⟩
  · push Not at hord
    have hz : ∀ n, x n = ι z ∨ x n = o₂ := by
      intro n
      rcases exists_eq (x n) with ⟨a, ha⟩ | ha
      · by_cases haz : a = z
        · subst haz; exact .inl ha
        · exact absurd ha (hord n a haz)
      · exact .inr ha
    have heq : ∀ n, x n = x 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h1 : x (n + 1) ∈ Sx (x n) (U n) := hsub' n (hxU (n + 1))
        rcases hz n with h | h
        · rw [h, Sx_z] at h1
          rcases hz (n + 1) with h' | h'
          · rw [h', ← h, ih]
          · rw [h'] at h1; exact absurd h1.2 (o₂_notMem_Vu 1)
        · rw [h, Sx_o₂] at h1
          rcases hz (n + 1) with h' | h'
          · rw [h'] at h1; exact absurd h1.2 (ι_z_notMem_Vd 1)
          · rw [h', ← h, ih]
    exact ⟨x 0, mem_iInter.2 fun n ↦ (heq n) ▸ hxU n⟩


end PiBase.DoubleOriginPlane
