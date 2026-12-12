module

public import Mathlib
public import PiBase.Lemmas.CutPoint
public import PiBase.Properties.HasClosedPoint
public import PiBase.Properties.HasCutPoint
public import PiBase.Properties.HasIsolatedPoint

/-!
# T000631: Has a cut point ∧ ¬Has a closed point ⇒ Has an isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cut point ∧ ¬Has a closed point ⇒ Has an isolated point -/
@[pibase topology T000631]
theorem hasIsolatedPoint_of_hasCutPoint_of_not_hasClosedPoint (X : Type*) [TopologicalSpace X]
    [HasCutPoint X] (h : ¬HasClosedPoint X) :
    HasIsolatedPoint X := by
  obtain ⟨p, hp⟩ := HasCutPoint.exists_cutPoint (X := X)
  obtain ⟨u, v, hu, hv, hcov, ⟨a, hap, hau⟩, ⟨b, hbp, hbv⟩, hd⟩ :=
    exists_open_split_of_not_isPreconnected_compl_singleton hp
  by_cases hpu : p ∈ u ∧ p ∈ v
  · refine ⟨p, ?_⟩
    have : ({p} : Set X) = u ∩ v := by
      ext x
      refine ⟨?_, fun ⟨hxu, hxv⟩ => ?_⟩
      · rintro rfl; exact hpu
      · by_contra hne
        exact hd x hne hxu hxv
    rw [this]
    exact hu.inter hv
  · exfalso
    by_cases hpuv : p ∈ u ∨ p ∈ v
    · obtain ⟨z, -, hzu, hzv⟩ := isPreconnected_univ u v hu hv
        (fun x _ => by
          by_cases hx : x = p
          · subst hx; exact hpuv
          · exact hcov x hx) ⟨a, mem_univ _, hau⟩ ⟨b, mem_univ _, hbv⟩
      have hzp : z ≠ p := by
        rintro rfl
        exact hpu ⟨hzu, hzv⟩
      exact hd z hzp hzu hzv
    · apply h
      refine ⟨⟨p, ?_⟩⟩
      have : ({p} : Set X) = (u ∪ v)ᶜ := by
        ext x
        refine ⟨?_, fun hx => ?_⟩
        · rintro rfl; exact hpuv
        · by_contra hne
          exact hx ((hcov x hne))
      rw [this]
      exact (hu.union hv).isClosed_compl

end PiBase
