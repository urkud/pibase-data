module

public import Mathlib
public import PiBase.Properties.PSpace
public import PiBase.Properties.SequentiallyDiscreteSpace

/-!
# Lemmas about P-spaces and sequentially discrete spaces

In a P-space, countable intersections of open sets are open and countable unions of closed sets
are closed.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

variable {X : Type*} [TopologicalSpace X] [PSpace X]

/-- In a P-space, the intersection of a countable family of open sets is open. -/
theorem PSpace.isOpen_biInter {ι : Type*} {s : Set ι} (hs : s.Countable) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsOpen (U i)) : IsOpen (⋂ i ∈ s, U i) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨g, rfl⟩ := hs.exists_eq_range hne
  rw [biInter_range]
  exact PSpace.isOpen_iInter _ fun n ↦ hU _ (mem_range_self n)

/-- In a P-space, the intersection of a countable family of open sets is open. -/
theorem PSpace.isOpen_iInter_countable {ι : Type*} [Countable ι] {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) : IsOpen (⋂ i, U i) := by
  simpa using PSpace.isOpen_biInter (s := univ) countable_univ fun i _ ↦ hU i

/-- In a P-space, the union of a countable family of closed sets is closed. -/
theorem PSpace.isClosed_iUnion_countable {ι : Type*} [Countable ι] {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) : IsClosed (⋃ i, F i) := by
  rw [← isOpen_compl_iff, compl_iUnion]
  exact PSpace.isOpen_iInter_countable fun i ↦ (hF i).isOpen_compl

/-- In a P-space, the union of a countable family of closed sets is closed. -/
theorem PSpace.isClosed_biUnion {ι : Type*} {s : Set ι} (hs : s.Countable) {F : ι → Set X}
    (hF : ∀ i ∈ s, IsClosed (F i)) : IsClosed (⋃ i ∈ s, F i) := by
  rw [← isOpen_compl_iff, compl_iUnion₂]
  exact PSpace.isOpen_biInter hs fun i hi ↦ (hF i hi).isOpen_compl

/-- In a regular P-space, every neighborhood of a point contains a clopen neighborhood of it. -/
theorem PSpace.exists_isClopen_subset [RegularSpace X] {x : X} {s : Set X} (hs : s ∈ 𝓝 x) :
    ∃ C, IsClopen C ∧ x ∈ C ∧ C ⊆ s := by
  have key : ∀ u : {u : Set X // u ∈ 𝓝 x}, ∃ t : {t : Set X // t ∈ 𝓝 x},
      IsClosed t.1 ∧ t.1 ⊆ interior u.1 := fun u ↦
    let ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 u.2)
    ⟨⟨t, ht⟩, htc, hts⟩
  choose g hgc hgs using key
  let t : ℕ → {u // u ∈ 𝓝 x} := fun n ↦ g^[n + 1] ⟨s, hs⟩
  have ht : ∀ n, t n = g (g^[n] ⟨s, hs⟩) := fun n ↦ Function.iterate_succ_apply' _ _ _
  have hsucc : ∀ n, t (n + 1) = g (t n) := fun n ↦ by
    rw [ht (n + 1)]
  have heq : ⋂ n, (t n).1 = ⋂ n, interior (t n).1 := by
    refine Subset.antisymm (fun y hy ↦ mem_iInter.2 fun n ↦ ?_)
      (iInter_mono fun _ ↦ interior_subset)
    have := mem_iInter.1 hy (n + 1)
    rw [hsucc] at this
    exact hgs _ this
  refine ⟨⋂ n, (t n).1, ⟨isClosed_iInter fun n ↦ ht n ▸ hgc _, ?_⟩,
    mem_iInter.2 fun n ↦ mem_of_mem_nhds (t n).2, ?_⟩
  · rw [heq]
    exact PSpace.isOpen_iInter _ fun _ ↦ isOpen_interior
  · refine (iInter_subset _ 0).trans ?_
    rw [ht 0]
    exact (hgs _).trans interior_subset


/-- In a P-space, the intersection of a countable family of open sets is open. -/
lemma PSpace.isOpen_sInter {X : Type*} [TopologicalSpace X] [PSpace X] {S : Set (Set X)}
    (hS : S.Countable) (hSo : ∀ U ∈ S, IsOpen U) : IsOpen (⋂₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  rw [sInter_range]
  exact PSpace.isOpen_iInter f fun n ↦ hSo _ (mem_range_self n)

/-- In a P-space, the union of a countable family of closed sets is closed. -/
lemma PSpace.isClosed_sUnion {X : Type*} [TopologicalSpace X] [PSpace X] {S : Set (Set X)}
    (hS : S.Countable) (hSc : ∀ C ∈ S, IsClosed C) : IsClosed (⋃₀ S) := by
  rw [← isOpen_compl_iff, compl_sUnion]
  exact PSpace.isOpen_sInter (hS.image _) (by
    rintro _ ⟨C, hC, rfl⟩; exact (hSc C hC).isOpen_compl)

/-- In a `T₁` P-space, every countable set is closed. -/
lemma PSpace.isClosed_of_countable {X : Type*} [TopologicalSpace X] [PSpace X] [T1Space X]
    {s : Set X} (hs : s.Countable) : IsClosed s := by
  simpa using PSpace.isClosed_biUnion hs fun x _ ↦ isClosed_singleton (x := x)

/-- In a sequentially discrete space, a sequence converging to `x` is eventually equal to
`x`. -/
lemma SequentiallyDiscreteSpace.eventually_eq_of_tendsto {X : Type*} [TopologicalSpace X]
    [SequentiallyDiscreteSpace X] {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    ∀ᶠ n in atTop, u n = x := by
  set v : ℕ → X := fun n ↦ if Even n then x else u (n / 2)
  have hv : Tendsto v atTop (𝓝 x) := by
    rw [tendsto_atTop']
    intro W hW
    obtain ⟨M, hM⟩ := (tendsto_atTop'.1 hu) W hW
    refine ⟨2 * M, fun n hn ↦ ?_⟩
    by_cases he : Even n
    · simp only [v, he, ite_true]
      exact mem_of_mem_nhds hW
    · simp only [v, he, ite_false]
      exact hM _ (by omega)
  obtain ⟨y, hy⟩ := SequentiallyDiscreteSpace.eventually_eq _ _ hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hxy : x = y := by simpa [v] using hN (2 * N) (by omega)
  refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
  have := hN (2 * m + 1) (by omega)
  simp only [v, show ¬Even (2 * m + 1) by simp, ite_false] at this
  rw [hxy, ← this]
  congr 1
  omega

end PiBase
