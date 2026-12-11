module

public import Mathlib

/-!
# Spaces with the cofinite topology (P000222)

Mathlib has the cofinite topology `TopologicalSpace.cofinite` and the type synonym
`CofiniteTopology X`, but no predicate saying that a given topology is the cofinite one.
-/

@[expose] public section

namespace PiBase

/-- A topological space has the cofinite topology if its open sets are the empty set
and the sets with finite complement. -/
@[mk_iff, pibase topology P000222]
class HasCofiniteTopology (X : Type*) [t : TopologicalSpace X] : Prop where
  eq_cofinite : t = .cofinite

end PiBase
