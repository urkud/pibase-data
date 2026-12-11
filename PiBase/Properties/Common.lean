module

public import Mathlib

/-!
# Auxiliary notions used to state π-Base properties

Covers, refinements, families of sets (point-finite, locally finite, discrete, …), networks,
selection principles and the corresponding games.

Collections of sets are `Set (Set X)`, as in π-Base ("a collection $\mathcal U$ of open sets").
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*}

/-! ### Covers and refinements -/

section Covers

variable [TopologicalSpace X]

/-- `𝒰` is an open cover of `X`. -/
def IsOpenSetCover (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ

/-- `𝒰` is an *$\omega$-cover* of `X`: a family of open sets such that every finite set is
contained in some member, and `X ∉ 𝒰`. -/
def IsOmegaCover (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ univ ∉ 𝒰 ∧ ∀ F : Set X, F.Finite → ∃ U ∈ 𝒰, F ⊆ U

/-- `𝒰` is a *$k$-cover* of `X`: a family of open sets such that every compact set is
contained in some member, and `X ∉ 𝒰`. -/
def IsKCover (𝒰 : Set (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧ univ ∉ 𝒰 ∧ ∀ K : Set X, IsCompact K → ∃ U ∈ 𝒰, K ⊆ U

end Covers

/-- `𝒱` refines `𝒰`: every member of `𝒱` is contained in some member of `𝒰`. -/
def Refines (𝒱 𝒰 : Set (Set X)) : Prop :=
  ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U

/-- The star of a point `x` with respect to `𝒰`: the union of the members of `𝒰`
containing `x`. -/
def pointStar (x : X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | x ∈ U}

/-- The star of a set `A` with respect to `𝒰`: the union of the members of `𝒰` meeting `A`. -/
def setStar (A : Set X) (𝒰 : Set (Set X)) : Set X :=
  ⋃₀ {U ∈ 𝒰 | (U ∩ A).Nonempty}

/-- `𝒱` is a star refinement of `𝒰`: the stars of members of `𝒱` refine `𝒰`. -/
def IsStarRefinement (𝒱 𝒰 : Set (Set X)) : Prop :=
  ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, setStar V 𝒱 ⊆ U

/-! ### Families of sets -/

/-- Every point belongs to finitely many members of `𝒱`. -/
def IsPointFinite (𝒱 : Set (Set X)) : Prop :=
  ∀ x, {V ∈ 𝒱 | x ∈ V}.Finite

/-- Every point belongs to countably many members of `𝒱`. -/
def IsPointCountable (𝒱 : Set (Set X)) : Prop :=
  ∀ x, {V ∈ 𝒱 | x ∈ V}.Countable

/-- Every member of `𝒱` meets finitely many members of `𝒱`. -/
def IsStarFinite (𝒱 : Set (Set X)) : Prop :=
  ∀ V ∈ 𝒱, {W ∈ 𝒱 | (V ∩ W).Nonempty}.Finite

/-- A family `𝒱` is `σ-P` if it is a countable union of families satisfying `P`. -/
def IsSigma (P : Set (Set X) → Prop) (𝒱 : Set (Set X)) : Prop :=
  ∃ 𝒱ₙ : ℕ → Set (Set X), 𝒱 = ⋃ n, 𝒱ₙ n ∧ ∀ n, P (𝒱ₙ n)

section Families

variable [TopologicalSpace X]

/-- Each point has a neighborhood meeting finitely many members of `𝒱`. -/
def IsLocallyFiniteFamily (𝒱 : Set (Set X)) : Prop :=
  LocallyFinite ((↑) : 𝒱 → Set X)

/-- Each point has a neighborhood meeting countably many members of `𝒱`. -/
def IsLocallyCountableFamily (𝒱 : Set (Set X)) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, {V ∈ 𝒱 | (V ∩ U).Nonempty}.Countable

/-- An indexed family is *discrete* if each point has a neighborhood meeting at most one
member of the family. -/
def IsDiscreteFamily {ι : Type*} (F : ι → Set X) : Prop :=
  ∀ x, ∃ U ∈ 𝓝 x, {i | (F i ∩ U).Nonempty}.Subsingleton

/-- A family of sets is *discrete* if each point has a neighborhood meeting at most one
member of the family. -/
def IsDiscreteSetFamily (𝒱 : Set (Set X)) : Prop :=
  IsDiscreteFamily ((↑) : 𝒱 → Set X)

/-- `𝒩` is a *network*: for every open `U` and `x ∈ U` there is `A ∈ 𝒩` with `x ∈ A ⊆ U`. -/
def IsNetwork (𝒩 : Set (Set X)) : Prop :=
  ∀ U, IsOpen U → ∀ x ∈ U, ∃ A ∈ 𝒩, x ∈ A ∧ A ⊆ U

/-- `𝒩` is a *$k$-network*: for every compact `K` and open `U ⊇ K` there is a finite
`𝒩' ⊆ 𝒩` with `K ⊆ ⋃ 𝒩' ⊆ U`. -/
def IsKNetwork (𝒩 : Set (Set X)) : Prop :=
  ∀ K U, IsCompact K → IsOpen U → K ⊆ U →
    ∃ 𝒩' ⊆ 𝒩, 𝒩'.Finite ∧ K ⊆ ⋃₀ 𝒩' ∧ ⋃₀ 𝒩' ⊆ U

/-- A countably infinite set `S` *converges to* `x` if every neighborhood of `x` contains all
but finitely many points of `S`. -/
def ConvergesTo (S : Set X) (x : X) : Prop :=
  S.Infinite ∧ S.Countable ∧ ∀ U ∈ 𝓝 x, (S \ U).Finite

/-- The topology of `X` is the final topology for the inclusions of the members of `𝒦`
(Mathlib's `IsCoherentWith`), where `𝒦` covers `X`. -/
def IsCoherentCover (𝒦 : Set (Set X)) : Prop :=
  ⋃₀ 𝒦 = univ ∧ IsCoherentWith 𝒦

end Families

/-! ### Selection principles and games

In the games below, in round `n` the first player chooses a family `𝒰 n ∈ A`, and the second
player chooses a subfamily of `𝒰 n` satisfying `P` (`Set.Finite` for `G_fin`,
`Set.Subsingleton` for `G_1`). The second player wins if the union of their choices
belongs to `B`.

For `G_1` we allow the second player to choose nothing; this makes no difference when the
families in `A` are nonempty and `B` is closed under adding sets, and it gives the expected
answer for the empty space. -/

/-- The selection principle `S(A, B)`: for every sequence of families in `A` one can choose
subfamilies satisfying `P` whose union belongs to `B`. -/
def SelectionPrinciple (A B : Set (Set (Set X))) (P : Set (Set X) → Prop) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ A) →
    ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒰 n ∧ P (𝒱 n)) ∧ ⋃ n, 𝒱 n ∈ B

/-- The second player has a winning (perfect information) strategy in the game `G(A, B)`:
the move in round `n` may depend on all moves `𝒰 0, …, 𝒰 n` of the first player. -/
def HasWinningStrategy (A B : Set (Set (Set X))) (P : Set (Set X) → Prop) : Prop :=
  ∃ σ : (n : ℕ) → (Fin (n + 1) → Set (Set X)) → Set (Set X),
    (∀ n h, σ n h ⊆ h (Fin.last n) ∧ P (σ n h)) ∧
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ A) → ⋃ n, σ n (fun i ↦ 𝒰 i) ∈ B

/-- The second player has a winning Markov strategy in the game `G(A, B)`: the move in
round `n` depends only on `n` and the latest move `𝒰 n` of the first player. -/
def HasMarkovWinningStrategy (A B : Set (Set (Set X))) (P : Set (Set X) → Prop) : Prop :=
  ∃ σ : ℕ → Set (Set X) → Set (Set X), (∀ n 𝒰, σ n 𝒰 ⊆ 𝒰 ∧ P (σ n 𝒰)) ∧
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ A) → ⋃ n, σ n (𝒰 n) ∈ B

/-! ### Spaces used as models -/

/-- The sphere $S^n ⊆ ℝ^{n+1}$. -/
abbrev Sphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The closed upper half-space $ℝ^n_+ = \{x ∈ ℝ^n \mid x_n ≥ 0\}$ (equal to $ℝ^0$ for `n = 0`). -/
def halfSpace (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, i.val + 1 = n → 0 ≤ x i}

end PiBase
