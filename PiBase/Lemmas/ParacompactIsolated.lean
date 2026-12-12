module

public import Mathlib

/-!
# Paracompactness of spaces with at most one non-isolated point
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A space in which every point other than `q` is isolated is paracompact. -/
theorem paracompactSpace_of_isOpen_singleton {Y : Type*} [TopologicalSpace Y] (q : Y)
    (h : ∀ x ≠ q, IsOpen ({x} : Set Y)) : ParacompactSpace Y := by
  classical
  refine ⟨fun α s hs hcov => ?_⟩
  obtain ⟨a0, ha0⟩ : ∃ a, q ∈ s a := by simpa using (hcov ▸ mem_univ q : q ∈ ⋃ a, s a)
  have hc : ∀ y, ∃ a, y ∈ s a := fun y => by simpa using (hcov ▸ mem_univ y : y ∈ ⋃ a, s a)
  choose c hc using hc
  refine ⟨Option Y, fun o => o.elim (s a0) fun y => if y ∈ s a0 then ∅ else {y}, ?_, ?_, ?_, ?_⟩
  · rintro (_ | y)
    · exact hs a0
    · by_cases hy : y ∈ s a0
      · simp [hy]
      · by_cases hq : y = q
        · exact absurd (hq ▸ ha0) hy
        · simpa [hy] using h y hq
  · refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ s a0
    · exact mem_iUnion.2 ⟨none, hy⟩
    · exact mem_iUnion.2 ⟨some y, by simp [hy]⟩
  · intro y
    by_cases hy : y ∈ s a0
    · refine ⟨s a0, (hs a0).mem_nhds hy, ?_⟩
      refine (finite_singleton (none : Option Y)).subset ?_
      rintro (_ | z) hz
      · rfl
      · obtain ⟨w, hw1, hw2⟩ := hz
        by_cases hz : z ∈ s a0
        · simp [hz] at hw1
        · simp [hz] at hw1
          subst hw1
          exact absurd hw2 hz
    · have hyq : y ≠ q := fun e => hy (e ▸ ha0)
      refine ⟨{y}, (h y hyq).mem_nhds rfl, ?_⟩
      refine (Set.toFinite ({none, some y} : Set (Option Y))).subset ?_
      rintro (_ | z) hz
      · simp
      · obtain ⟨w, hw1, hw2⟩ := hz
        by_cases hz : z ∈ s a0
        · simp [hz] at hw1
        · simp [hz] at hw1
          simp_all
  · rintro (_ | y)
    · exact ⟨a0, subset_rfl⟩
    · by_cases hy : y ∈ s a0
      · exact ⟨a0, by simp [hy]⟩
      · exact ⟨c y, by simpa [hy] using hc y⟩

/-- A paracompact preirreducible (hyperconnected) space is compact. -/
theorem compactSpace_of_paracompactSpace_of_preirreducibleSpace (Y : Type*) [TopologicalSpace Y]
    [ParacompactSpace Y] [PreirreducibleSpace Y] : CompactSpace Y := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} s hs hcov => ?_⟩
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y⟩⟩
  · exact ⟨∅, by simp⟩
  have hcov' : ⋃ i, s i = univ := eq_univ_of_univ_subset hcov
  obtain ⟨β, t, hto, htc, htf, hts⟩ := ParacompactSpace.locallyFinite_refinement ι s hs hcov'
  obtain ⟨W, hW, hWf⟩ := htf y
  have hfin : {b | (t b).Nonempty}.Finite := by
    refine hWf.subset fun b hb => ?_
    have hd := (hto b).dense hb
    obtain ⟨z, hz⟩ := hd.inter_open_nonempty (interior W) isOpen_interior
      ⟨y, mem_interior_iff_mem_nhds.2 hW⟩
    exact ⟨z, hz.2, interior_subset hz.1⟩
  choose a ha using hts
  refine ⟨hfin.toFinset.image a, fun z _ => ?_⟩
  obtain ⟨b, hb⟩ := mem_iUnion.1 (htc ▸ mem_univ z)
  simp only [mem_iUnion, Finset.mem_image, Finite.mem_toFinset, mem_ofPred_eq]
  exact ⟨a b, ⟨b, ⟨z, hb⟩, rfl⟩, ha b hb⟩

end PiBase
