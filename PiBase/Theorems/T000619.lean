module

public import Mathlib
public import PiBase.Lemmas.CutPoint
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000619: Hyperconnected ∧ Has a cut point ⇒ Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hyperconnected ∧ Has a cut point ⇒ Has an isolated point -/
@[pibase topology T000619]
theorem hasIsolatedPoint_of_preirreducibleSpace_of_hasCutPoint (X : Type*) [TopologicalSpace X]
    [PreirreducibleSpace X] [HasCutPoint X] :
    HasIsolatedPoint X := by
  obtain ⟨p, hp⟩ := HasCutPoint.exists_cutPoint (X := X)
  obtain ⟨u, v, hu, hv, hcov, ⟨a, hap, hau⟩, ⟨b, hbp, hbv⟩, hd⟩ :=
    exists_open_split_of_not_isPreconnected_compl_singleton hp
  obtain ⟨z, -, hzu, hzv⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) u v hu hv
    ⟨a, mem_univ _, hau⟩ ⟨b, mem_univ _, hbv⟩
  have hzp : z = p := by
    by_contra hne
    exact hd z hne hzu hzv
  subst hzp
  refine ⟨z, ?_⟩
  have : ({z} : Set X) = u ∩ v := by
    ext x
    refine ⟨?_, fun ⟨hxu, hxv⟩ => ?_⟩
    · rintro rfl; exact ⟨hzu, hzv⟩
    · by_contra hne
      exact hd x hne hxu hxv
  rw [this]
  exact hu.inter hv

end PiBase
