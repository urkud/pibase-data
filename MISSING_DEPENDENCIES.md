# Major missing dependencies

This file is maintained by hand, unlike `UNFORMALIZED.md`, which `lake exe pibase unformalized`
generates. It lists the larger results missing from Mathlib (and from this repo) that block π-Base
theorems and traits whose formalization has already been attempted. Proving one of these would
unblock everything listed under it. Entries not listed here either have not been attempted yet or
failed for reasons that were not recorded.

## Metrization, paracompactness and refinements

- **Bing's metrization theorem** (collectionwise normal developable spaces are metrizable):
  T000713.
- **Michael / Foged metrization** (regular first-countable spaces with a σ-locally finite
  k-network): T000820.
- **Stone's / Bing's σ-discrete closed refinements** (fully normal or developable spaces have
  σ-discrete closed refinements): T000729, T000730; Bing/Worrell
  σ-locally finite closed refinements: T000788.
- **Michael–Nagami theorem** (metacompact collectionwise normal regular ⇒ paracompact): T000686.
- **Michael: F_σ subsets of paracompact regular spaces are paracompact**: T000745.
- **Yasui: submetacompact normal spaces are shrinking** (gluing countably many shrinkings):
  T000545.
- **Dowker's theorem** (for normal X, X × [0,1] is normal iff X is countably paracompact): T000158,
  T000159.
- **LOTS with a G_δ-diagonal is metrizable**: T000721, T000756.
- **Countably compact spaces with a G_δ-diagonal are compact** (Chaber): T000738.
- **Submetrizability of strongly collectionwise normal spaces with a G_δ-diagonal**: T000739.
- **Scattered paracompact T₂ ⇒ ultraparacompact** (Cantor–Bendixson induction): T000724.
- **Weakly locally compact regular para-Lindelöf ⇒ strongly paracompact**: T000812.
- **Mansfield: fully normal ordinal spaces are σ-compact** (zb 0078.14803, math.SE 5117290):
  T000821.

## Monotone normality and GO-spaces

- **GO-spaces are monotonically normal**: T000629.
- **Monotonically normal ⇒ countably paracompact** (Kunen–Vaughan ch. 17): T000664.
- **Monotonically normal ⇒ hereditarily collectionwise normal** (Heath–Lutzer–Zenor): T000668.
- **Embedding GO-spaces into ℝ / LOTS**: T000463.
- **GO-spaces are strongly collectionwise normal** (Kemoto et al.): T000822.
- **Balogh–Rudin / Kemoto: monotonically normal spaces are shrinking**: T000805.
- **Locally orderable spaces** (Pikul, Cor. 4.7 and Lemma 3.1a; α₁ via math.SE 5116648; connected
  LOTS are locally compact, T000203): T000753, T000754, T000755, T000808, T000809.
- **Totally disconnected LOTS are zero-dimensional; regular locally zero-dimensional spaces are
  zero-dimensional** (math.SE 5098565): T000794.
- **Sierpiński: countable metrizable spaces embed in ℚ**: T000773.

## Symmetrizable and semimetrizable spaces

- **Lin–Yun: symmetrizable + countable extent ⇒ hereditarily Lindelöf**: T000627.
- **Arhangel'skii: in a symmetrizable Fréchet–Urysohn US space balls are neighborhoods**: T000628.

## Čech completeness and Stone–Čech compactification

- **Čech complete ⇒ k-space**: T000623.
- **G_δ subsets of βX and Baire-type constructions in Čech complete spaces**: T000642, T000645.

## Proximal spaces and games

- **Bell's results on proximal spaces** (collectionwise normality, countable paracompactness,
  productivity): T000707, T000708; also the trait "Michael line is not proximal" (S000063,
  P000076).
- **Markov Menger ⇔ Markov Ω-Menger**: T000726.
- **Strategy transfer to ω-covers** (math.SE 4738368): T000353, T000355, T000379.

## Selection principles on ℝ

- **The irrationals (ℕ^ℕ) are not Menger** (plus Menger is closed-hereditary): traits S000058
  P000066 and S000062 P000066.
- **The Sorgenfrey line is not Menger**: trait S000069 P000066.

## Cardinal functions and set theory

- **Hajnal–Juhász bound |X| ≤ 2^{s(X)ψ(X)}** (Erdős–Rado): T000741.
- **Gruenhage's Theorem 3.7 on W-spaces** (free-set argument): T000582.
- **Ultrafilter arguments below measurable cardinals**: T000691.
- **Hodel: t(X) ≤ s(X) for compact Hausdorff X**: T000804.
- **Alas–Wilson: compact hereditarily Lindelöf spaces are sequentially compact**: T000806.
- **Mazurkiewicz–Sierpiński classification of countable compact spaces**: T000758.
- **ω₁ is not paracompact / not realcompact** (feasible, ~150 lines each with the existing
  ordinal lemmas): T000807, T000810.
- **Cantor–Bendixson rank argument for scattered K₁-Hausdorff sequentially discrete spaces**:
  T000813.

## Realcompactness

- **Realcompactness theory** (Gillman–Jerison 8.18; realcompactness of paracompact or
  submetrizable spaces; Zenor): T000382, T000742, T000743.

## Connectedness and continua

- **Non-cut points of compact connected spaces** (Honari–Bahrampour; Zorn on minimal closed
  connected sets): T000638.
- **Two forms of biconnectedness are equivalent** (no partition into two disjoint connected
  sets with ≥ 2 points ⇔ no two such disjoint sets; math.SE 4654942): T000702, T000723,
  T000811.
- **Arcs inside paths in US spaces** (`PiBase/Lemmas/Arc.lean` only covers T₂): T000709.
- **Classification of connected door spaces**: T000700, T000701.
- **Hereditarily connected compact sober spaces of size < 𝔠 are spectral** (math.SE): T000675.

## Manifolds and algebraic topology

- **Invariance of domain**: T000536, T000761.
- **Homology / degree theory** (compact manifolds are not contractible): T000685.
- **Connected manifolds are homogeneous** (feasible, roughly 200 lines): T000684.
- **Embedding theorems for manifolds**: T000461.

## Other

- **Henriksen–Woods**: T000399.
- **Herrlich**: T000462.
- **Tkachuk**: T000476.
- **Buzyakova: hereditarily normal topological groups**: T000737.
- **Brian, “The Toronto Problem”, Theorem 6.1** (zb 1286.54032): T000819.

## Specific spaces

- **Irrational slope topology (S000067)**: locally metrizable (long but elementary); homogeneous
  and uncountably many self-maps (Banakh et al.); semimetrizable (math.SE semimetric).
- **Deleted diameter topology (S000068)**: not countably paracompact (Steen–Seebach item 6); not
  developable (Baire category on ℝ²); strongly Choquet (math.SE strategy).
