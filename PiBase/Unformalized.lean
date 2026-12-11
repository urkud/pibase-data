module

public import Mathlib
public import PiBase.Meta

/-!
# Entries that are not (yet) formalized

Each `pibase_unformalized` line records why a π-Base space or property has no Lean counterpart
yet.
Most of them need a transfinite or choice-based construction, are pure existence results,
or are elaborate constructions from research papers. We deliberately do not add placeholder
definitions, to avoid recording an unfaithful topology.

Remove the corresponding line when formalizing a space.
-/

pibase_unformalized S000057 "requires a choice of a sequence of rationals converging to each irrational"
pibase_unformalized S000080 "requires a fixed partition of ℚ ∩ (0,1) into countably many dense subsets"
pibase_unformalized S000088 "\"Jones machine\": a quotient of a two-sided sequence of glued copies of the deleted Tychonoff plank"
pibase_unformalized S000089 "a point removed from S000088"
pibase_unformalized S000090 "built from S000088 with a bijection X×X ≃ ω₁"
pibase_unformalized S000092 "\"Jones machine\" applied to the Thomas plank"
pibase_unformalized S000100 "carrier is an intricate poset of partial functions ℤ ⇀ {0,1}"
pibase_unformalized S000109 "transfinite recursion over 2^𝔠-many countable subsets of βω"
pibase_unformalized S000121 "transfinite recursion over all closed subsets of the plane"
pibase_unformalized S000122 "intricate construction on finite integer sequences"
pibase_unformalized S000123 "intricate inter-row neighborhood structure on ℚ × ω"
pibase_unformalized S000124 "subspace of S000123"
pibase_unformalized S000127 "existence/uniqueness result; no explicit carrier"
pibase_unformalized S000128 "transfinite recursion using an indecomposable continuum"
pibase_unformalized S000132 "metric defined via natural densities of sequences"
pibase_unformalized S000147 "construction requires the Continuum Hypothesis"
pibase_unformalized S000148 "construction requires the Continuum Hypothesis"
pibase_unformalized S000161 "no explicit description in the README (cites a paper)"
pibase_unformalized S000171 "existence result in ZFC; no explicit carrier"
pibase_unformalized S000172 "existence result in ZFC; no explicit carrier"
pibase_unformalized S000177 "elaborate paper construction"
pibase_unformalized S000178 "subspace of S000177"
pibase_unformalized S000179 "a specific subgroup of ℝ^{ω₁} of size ω₁"
pibase_unformalized S000180 "elaborate paper construction"
pibase_unformalized S000183 "defined by a minimality property on a disjoint union"
pibase_unformalized S000197 "elaborate \"van Douwen line\" construction"
pibase_unformalized S000216 "requires choices of limit points in βℕ"

-- Properties
pibase_unformalized P000141 "quantifies over all compact Hausdorff spaces; Mathlib's `CompactlyGeneratedSpace` only uses those in the universe of `X`, and it is not clear that this is equivalent"
pibase_unformalized P000148 "defined via P000141, see there"
pibase_unformalized P000171 "quantifies over all compact Hausdorff spaces, as P000141"
