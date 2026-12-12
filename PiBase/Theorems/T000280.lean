module

public import Mathlib
public import PiBase.Properties.LocallyCountableSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000280: Locally countable ∧ $T_1$ ⇒ Totally path disconnected

The key step is a Sierpiński-type argument: a continuous map from a compact Hausdorff,
locally connected, preconnected space to a $T_1$ space in which every point has a countable
open neighborhood is constant. We show that the set `O` of points near which the map is
constant is everything: otherwise the Baire category theorem applied to a closed neighborhood
of a point of the (compact) complement of `O` produces a connected open set on which the map
is constant, contradicting the definition of `O`.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- A continuous map from a compact Hausdorff, locally connected, preconnected space to a $T_1$
space in which every point has a countable open neighborhood is constant. -/
theorem apply_eq_of_continuous_of_forall_countable_nhds {Y Z : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] [LocallyConnectedSpace Y] [PreconnectedSpace Y]
    [TopologicalSpace Z] [T1Space Z] (hZ : ∀ z : Z, ∃ U, IsOpen U ∧ z ∈ U ∧ U.Countable)
    (g : Y → Z) (hg : Continuous g) (a b : Y) : g a = g b := by
  set O := {y | g ⁻¹' {g y} ∈ 𝓝 y}
  suffices hO : ∀ y, y ∈ O from
    ((IsLocallyConstant.iff_eventually_eq g).2 fun y => hO y).apply_eq_of_preconnectedSpace a b
  by_contra! hx0
  obtain ⟨x0, hx0⟩ := hx0
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun y hy => by
    filter_upwards [eventually_mem_nhds_iff.2 hy] with w hw
    have : g w = g y := mem_of_mem_nhds hw
    simpa [O, this] using hw
  obtain ⟨U, hUo, hxU, hUc⟩ := hZ (g x0)
  obtain ⟨C, hCn, hCc, hCU⟩ :=
    exists_mem_nhds_isClosed_subset ((hUo.preimage hg).mem_nhds hxU)
  set B := Oᶜ ∩ C
  have hBc : IsClosed B := hOo.isClosed_compl.inter hCc
  have : CompactSpace B := isCompact_iff_compactSpace.1 hBc.isCompact
  have : BaireSpace B := BaireSpace.of_t2Space_locallyCompactSpace
  have : Countable U := hUc.to_subtype
  let f : U → Set B := fun p => (↑) ⁻¹' (g ⁻¹' {(p : Z)})
  have hfc : ∀ p, IsClosed (f p) := fun p =>
    (isClosed_singleton.preimage hg).preimage continuous_subtypeVal
  have hfU : ⋃ p, f p = univ :=
    eq_univ_of_forall fun y => mem_iUnion.2 ⟨⟨g y, hCU y.2.2⟩, rfl⟩
  have hd := dense_iUnion_interior_of_closed hfc hfU
  obtain ⟨s, hsC, hs⟩ := hd.inter_open_nonempty ((↑) ⁻¹' interior C)
    (isOpen_interior.preimage continuous_subtypeVal)
    ⟨⟨x0, hx0, mem_of_mem_nhds hCn⟩, mem_interior_iff_mem_nhds.2 hCn⟩
  obtain ⟨p, hp⟩ := mem_iUnion.1 hs
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 (isOpen_interior (s := f p))
  have hsV : (s : Y) ∈ V := by rw [← mem_preimage, hV]; exact hp
  have hgs : g s = p := interior_subset hp
  have hVB : ∀ y ∈ V ∩ interior C, y ∈ O ∨ g y = p := by
    rintro y ⟨hyV, hyC⟩
    by_cases hyO : y ∈ O
    · exact Or.inl hyO
    right
    have : (⟨y, hyO, interior_subset hyC⟩ : B) ∈ interior (f p) := by rw [← hV]; exact hyV
    exact interior_subset this
  obtain ⟨V', ⟨hV'o, hxV', hV'conn⟩, hV'sub⟩ :=
    (LocallyConnectedSpace.open_connected_basis (s : Y)).mem_iff.1
      ((hVo.inter isOpen_interior).mem_nhds ⟨hsV, hsC⟩)
  have key : ∀ y ∈ V', g y = p := by
    intro y hy
    by_contra hyp
    have hsub := hV'conn.isPreconnected.subset_left_of_subset_union
      (u := (g ⁻¹' {g y})ᶜ) (v := interior (g ⁻¹' {g y}))
      (isClosed_singleton.preimage hg).isOpen_compl isOpen_interior
      (disjoint_compl_left.mono_right interior_subset) ?_
      ⟨s, hxV', by simp [hgs, Ne.symm hyp]⟩
    · exact hsub hy rfl
    · intro z hz
      by_cases hzy : g z = g y
      · right
        rcases hVB z (hV'sub hz) with h | h
        · rw [mem_interior_iff_mem_nhds, ← hzy]; exact h
        · exact absurd (h ▸ hzy).symm hyp
      · exact Or.inl hzy
  have : (s : Y) ∈ O := by
    change g ⁻¹' {g s} ∈ 𝓝 (s : Y)
    filter_upwards [hV'o.mem_nhds hxV'] with z hz
    simp [key z hz, hgs]
  exact s.2.1 this

/-- Locally countable ∧ $T_1$ ⇒ Totally path disconnected -/
@[pibase topology T000280]
theorem totallyPathDisconnectedSpace_of_locallyCountableSpace_of_t1Space (X : Type*)
    [TopologicalSpace X] [LocallyCountableSpace X] [T1Space X] :
    TotallyPathDisconnectedSpace X := by
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc 0 1).locallyPathConnectedSpace
  refine ⟨fun γ s t => apply_eq_of_continuous_of_forall_countable_nhds (fun z => ?_) γ
    γ.continuous s t⟩
  obtain ⟨U, ⟨hUo, hUc⟩, hzU, -⟩ :=
    LocallyCountableSpace.isTopologicalBasis.exists_subset_of_mem_open (mem_univ z) isOpen_univ
  exact ⟨U, hUo, hzU, hUc⟩

end PiBase
