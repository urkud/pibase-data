module

public import Mathlib
public import PiBase.Properties.HereditarilyParacompactSpace
public import PiBase.Lemmas.ParacompactIsolated

/-!
# T000786: Hereditarily paracompact ∧ Hyperconnected ⇒ Noetherian
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily paracompact ∧ Hyperconnected ⇒ Noetherian -/
@[pibase topology T000786]
theorem noetherianSpace_of_hereditarilyParacompactSpace_of_preirreducibleSpace (X : Type*)
    [TopologicalSpace X] [HereditarilyParacompactSpace X] [PreirreducibleSpace X] :
    TopologicalSpace.NoetherianSpace X := by
  refine noetherianSpace_iff_opens X |>.2 fun U => ?_
  have : ParacompactSpace U := HereditarilyParacompactSpace.paracompact (U : Set X)
  have : PreirreducibleSpace U :=
    Subtype.preirreducibleSpace
      ((PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset U.2 (subset_univ _))
  have := compactSpace_of_paracompactSpace_of_preirreducibleSpace U
  exact isCompact_iff_compactSpace.2 this

end PiBase
