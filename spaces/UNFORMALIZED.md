# Spaces not yet formalized

Of the 222 spaces in `spaces/*/README.md`, **196** are formalized in
`RequestProject/PiBase/` (each as a carrier type with a `TopologicalSpace`
instance, no properties proved yet — see `RequestProject/PiBase/Spaces.lean`).

The following **26** spaces are not yet formalized. They all require either
a transfinite/choice-based construction (so no concrete carrier can be written
down in ZFC without substantial extra development), or an elaborate ad-hoc
construction from a research paper whose faithful transcription is a project in
itself. They are listed here so the gap is explicit; none of them are formalized
with a placeholder/`sorry`, to avoid recording an unfaithful definition.

| uid | name | reason not yet formalized |
|-----|------|---------------------------|
| S000080 | B. Scott's modified Arens square | requires a fixed partition of `ℚ ∩ (0,1)` into countably many dense subsets |
| S000088 | Tychonoff corkscrew | "Jones machine": a quotient of a two-sided sequence of glued copies of the deleted Tychonoff plank |
| S000089 | Deleted Tychonoff corkscrew | a point removed from S000088 |
| S000090 | Hewitt's condensed corkscrew | built from S000088 with a bijection `X×X ≃ ω₁` |
| S000092 | Thomas corkscrew | "Jones machine" applied to the Thomas plank |
| S000100 | David Gao's ultraconnected non-contractible space | carrier is an intricate poset of partial functions `ℤ ⇀ {0,1}` |
| S000109 | Novak space | transfinite recursion over `2^𝔠`-many countable subsets of `βω` |
| S000121 | Bernstein's connected set | transfinite recursion over all closed subsets of the plane |
| S000122 | Gustin's sequence space | intricate construction on finite integer sequences |
| S000123 | Roy's lattice space | intricate inter-row neighborhood structure on `ℚ × ω` |
| S000124 | Roy's lattice subspace | subspace of S000123 |
| S000127 | Pseudo-arc | existence/uniqueness result; no explicit carrier |
| S000128 | Miller's biconnected set | transfinite recursion using an indecomposable continuum |
| S000132 | Duncan's space | metric defined via natural densities of sequences |
| S000147 | (CH) special Luzin set `L` | construction requires the Continuum Hypothesis |
| S000148 | (CH) generic Luzin set `H` | construction requires the Continuum Hypothesis |
| S000161 | Van Douwen's anti-Hausdorff Fréchet space | no explicit description in the README (cites a paper) |
| S000171 | Brian's Example | existence result in ZFC; no explicit carrier |
| S000172 | Kannan-Rajagopalan-Hart space | existence result in ZFC; no explicit carrier |
| S000177 | Misra's space `E₀` | elaborate paper construction |
| S000178 | Misra's subspace of `E₀` | subspace of S000177 |
| S000179 | The Peng-Wu group | a specific subgroup of `ℝ^{ω₁}` of size `ω₁` |
| S000180 | Solomon's scattered space | elaborate paper construction |
| S000183 | KP Hart's modified cocountable topology | defined by a minimality property on a disjoint union |
| S000197 | Rudin's nonmetrizable manifold | elaborate "van Douwen line" construction |
| S000216 | Katětov's non-normal subspace of `βℕ` | requires choices of limit points in `βℕ` |
