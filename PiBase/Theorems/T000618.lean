module

public import Mathlib
public import PiBase.Lemmas.CutPoint
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000618: Ultraconnected ∧ Has a cut point ⇒ Has a closed point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Ultraconnected ∧ Has a cut point ⇒ Has a closed point -/
@[pibase topology T000618]
theorem hasClosedPoint_of_ultraconnectedSpace_of_hasCutPoint (X : Type*) [TopologicalSpace X]
    [UltraconnectedSpace X] [HasCutPoint X] :
    HasClosedPoint X := by
  obtain ⟨p, hp⟩ := HasCutPoint.exists_cutPoint (X := X)
  obtain ⟨u, v, hu, hv, hcov, ⟨a, hap, hau⟩, ⟨b, hbp, hbv⟩, hd⟩ :=
    exists_open_split_of_not_isPreconnected_compl_singleton hp
  obtain ⟨z, hz1, hz2⟩ := UltraconnectedSpace.inter_nonempty _ _ hv.isClosed_compl
    hu.isClosed_compl ⟨a, hd a hap hau⟩ ⟨b, fun h => hd b hbp h hbv |>.elim⟩
  have hzp : z = p := by
    by_contra hne
    rcases hcov z hne with h | h
    · exact hz2 h
    · exact hz1 h
  subst hzp
  refine ⟨z, ?_⟩
  have : ({z} : Set X) = vᶜ ∩ uᶜ := by
    ext x
    refine ⟨?_, fun ⟨hxv, hxu⟩ => ?_⟩
    · rintro rfl; exact ⟨hz1, hz2⟩
    · by_contra hne
      rcases hcov x hne with h | h
      · exact hxu h
      · exact hxv h
  rw [this]
  exact hv.isClosed_compl.inter hu.isClosed_compl

end PiBase
