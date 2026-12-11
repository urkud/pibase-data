module

public import Mathlib
public import PiBase.Constructors

/-!
# pi-base spaces S000001 – S000024

Definitions of the carrier sets and topologies of the spaces
`spaces/S000001` through `spaces/S000024` of the pi-base database.
Only the spaces (set + topology) are defined here; no properties are proved.
-/

@[expose] public section

namespace PiBase

open Set TopologicalSpace

/-- **S000001** — Discrete topology on `{0,1}`.
The two-point set `Fin 2` carries the discrete topology. -/
@[pibase topology S000001]
abbrev DiscreteTwoPoint : Type := Fin 2

/-- **S000002** — Discrete topology on `ω`.
The natural numbers `ℕ` carry their (standard) discrete topology. -/
@[pibase topology S000002]
abbrev DiscreteNat : Type := ℕ

/-- **S000003** — Discrete topology on `ℝ`. -/
@[pibase topology S000003]
structure DiscreteReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace DiscreteReal := ⊥

/-- **S000004** — Indiscrete topology on `{0,1}`. -/
@[pibase topology S000004]
structure IndiscreteTwoPoint where
  /-- the underlying point of `Fin 2` -/
  val : Fin 2

instance : TopologicalSpace IndiscreteTwoPoint := ⊤

/-- **S000005** — Odd-Even topology on `ℕ`:
the topology with basis the pairs `{2k-1, 2k}` for `k ≥ 1`. -/
@[pibase topology S000005]
structure OddEven where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace OddEven :=
  generateFrom {S | ∃ k : ℕ, 1 ≤ k ∧ S = {x : OddEven | x.val = 2 * k - 1 ∨ x.val = 2 * k}}

/-- **S000006** — Deleted integer topology on `ℝ ∖ ℤ`:
the topology with basis the open unit intervals `(n, n+1)` for `n ∈ ℤ`. -/
@[pibase topology S000006]
structure DeletedInteger where
  /-- a real number that is not an integer -/
  val : ℝ
  /-- proof that the value is not an integer -/
  not_int : ∀ n : ℤ, (n : ℝ) ≠ val

instance : TopologicalSpace DeletedInteger :=
  generateFrom {S | ∃ n : ℤ, S = {x : DeletedInteger | (n : ℝ) < x.val ∧ x.val < n + 1}}

/-- **S000007** — Particular point topology on a three-point set (`p = 0`). -/
@[pibase topology S000007]
structure ParticularPointThree where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ParticularPointThree := particularPointTopology (⟨0⟩ : ParticularPointThree)

/-- **S000008** — Particular point topology on a countably infinite set (`p = 0`). -/
@[pibase topology S000008]
structure ParticularPointNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace ParticularPointNat := particularPointTopology (⟨0⟩ : ParticularPointNat)

/-- **S000009** — Particular point topology on `ℝ` (`p = 0`). -/
@[pibase topology S000009]
structure ParticularPointReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace ParticularPointReal := particularPointTopology (⟨0⟩ : ParticularPointReal)

/-- **S000010** — Sierpiński space: `{0,1}` with open sets `{∅, {0}, X}`,
i.e. the particular point topology with particular point `0`. -/
@[pibase topology S000010]
structure Sierpinski where
  /-- the underlying point of `Fin 2` -/
  val : Fin 2

instance : TopologicalSpace Sierpinski := particularPointTopology (⟨0⟩ : Sierpinski)

/-- **S000011** — Excluded point topology on a three-point set (`p = 0`). -/
@[pibase topology S000011]
structure ExcludedPointThree where
  /-- the underlying point of `Fin 3` -/
  val : Fin 3

instance : TopologicalSpace ExcludedPointThree := excludedPointTopology (⟨0⟩ : ExcludedPointThree)

/-- **S000012** — Excluded point topology on a countably infinite set (`p = 0`). -/
@[pibase topology S000012]
structure ExcludedPointNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace ExcludedPointNat := excludedPointTopology (⟨0⟩ : ExcludedPointNat)

/-- **S000013** — Excluded point topology on `ℝ` (`p = 0`). -/
@[pibase topology S000013]
structure ExcludedPointReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace ExcludedPointReal := excludedPointTopology (⟨0⟩ : ExcludedPointReal)

/-- **S000014** — Either-Or topology on `[-1,1]`:
`U` is open iff `0 ∉ U` or `(-1,1) ⊆ U`. -/
@[pibase topology S000014]
structure EitherOr where
  /-- a real number in `[-1,1]` -/
  val : ℝ
  /-- proof that the value lies in `[-1,1]` -/
  mem : -1 ≤ val ∧ val ≤ 1

instance : TopologicalSpace EitherOr :=
  generateFrom
    ({S | ∃ x : ℝ, x ≠ 0 ∧ S = {p : EitherOr | p.val = x}} ∪
      {{p : EitherOr | -1 < p.val ∧ p.val < 1}})

/-- **S000015** — Cofinite topology on `ω`. -/
@[pibase topology S000015]
structure CofiniteNat where
  /-- the underlying natural number -/
  val : ℕ

instance : TopologicalSpace CofiniteNat := cofiniteTopology CofiniteNat

/-- **S000016** — Cofinite topology on `ℝ`. -/
@[pibase topology S000016]
structure CofiniteReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CofiniteReal := cofiniteTopology CofiniteReal

/-- **S000017** — Cocountable topology on `ℝ`. -/
@[pibase topology S000017]
structure CocountableReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CocountableReal := cocountableTopology CocountableReal

/-- **S000018** — Double pointed cocountable topology on `ℝ`:
the product of S000017 (cocountable `ℝ`) and S000004 (indiscrete two-point space). -/
@[pibase topology S000018]
abbrev DoublePointedCocountableReal : Type := CocountableReal × IndiscreteTwoPoint

/-- **S000019** — Compact complement topology on `ℝ`:
`U` is open iff `U = ∅` or its (Euclidean) complement is compact. -/
@[pibase topology S000019]
structure CompactComplementReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace CompactComplementReal :=
  generateFrom {S | ∃ K : Set ℝ, IsCompact K ∧ S = {x : CompactComplementReal | x.val ∉ K}}

/-- **S000020** — Fort space on a countably infinite set:
the one-point compactification of the discrete space `ℕ`. -/
@[pibase topology S000020]
abbrev CountableFortSpace : Type := OnePoint ℕ

/-- **S000022** — Fortissimo space on `ℝ`: every point other than `0` is isolated
and neighborhoods of `0` are the cocountable sets containing `0`. -/
@[pibase topology S000022]
structure FortissimoReal where
  /-- the underlying real number -/
  val : ℝ

instance : TopologicalSpace FortissimoReal := fortissimoTopology (⟨0⟩ : FortissimoReal)

/-- **S000023** — Arens-Fort space on `ℕ × ℕ`: every point except `(0,0)` is isolated,
and a set containing `(0,0)` is open iff it contains all but finitely many points in
all but finitely many columns. -/
@[pibase topology S000023]
structure ArensFort where
  /-- the underlying pair of natural numbers -/
  val : ℕ × ℕ

instance : TopologicalSpace ArensFort :=
  generateFrom
    ({S | ∃ p : ℕ × ℕ, p ≠ (0, 0) ∧ S = {x : ArensFort | x.val = p}} ∪
      {S | ∃ (F : Finset ℕ) (g : ℕ → Finset ℕ),
        S = {x : ArensFort | x.val = (0, 0) ∨ (x.val.1 ∉ F ∧ x.val.2 ∉ g x.val.1)}})

/-- **S000024** — Modified Fort space on `ℝ ∪ {∞₁, ∞₂}`: points of `ℝ` are isolated and
neighborhoods of each `∞ᵢ` are the cofinite subsets containing that point. Here the two
ideal points are modeled by `Bool`. -/
@[pibase topology S000024]
structure ModifiedFort where
  /-- a point of `ℝ ⊕ Bool` (`Bool` indexing the two ideal points) -/
  val : ℝ ⊕ Bool

instance : TopologicalSpace ModifiedFort :=
  generateFrom
    ({S | ∃ r : ℝ, S = {x : ModifiedFort | x.val = Sum.inl r}} ∪
      {S | ∃ b : Bool, (∃ x ∈ S, x.val = Sum.inr b) ∧ Sᶜ.Finite})

end PiBase
