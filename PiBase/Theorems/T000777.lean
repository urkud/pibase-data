module

public import Mathlib
public import PiBase.Properties.TopologicalManifold
public import PiBase.Properties.TopologicalManifoldWithBoundary
public import PiBase.Lemmas.HalfSpaceEmbedding

/-!
# T000777: Topological $n$-manifold ⇒ Topological $n$-manifold with boundary
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Topological $n$-manifold ⇒ Topological $n$-manifold with boundary -/
@[pibase topology T000777]
theorem topologicalManifoldWithBoundary_of_topologicalManifold (X : Type*) [TopologicalSpace X]
    [TopologicalManifold X] :
    TopologicalManifoldWithBoundary X := by
  obtain ⟨n, hn⟩ := LocallyNEuclideanSpace.exists_dim (X := X)
  obtain ⟨ψ, hψ⟩ := exists_isOpenEmbedding_halfSpace n
  exact
    { exists_dim := ⟨n, fun x => by
        obtain ⟨U, V, hU, hV, ⟨e⟩⟩ := hn x
        exact ⟨U, ψ '' V, hU, hψ.isOpenMap V hV, ⟨e.trans (hψ.isEmbedding.homeomorphImage V)⟩⟩⟩ }

end PiBase
