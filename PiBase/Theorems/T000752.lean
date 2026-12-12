module

public import Mathlib
public import PiBase.Properties.LocallyOrderableSpace

/-!
# T000752: Locally orderable ∧ Regular ⇒ $T_{3 \frac{1}{2}}$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Locally orderable ∧ Regular ⇒ $T_{3 \frac{1}{2}}$ -/
@[pibase topology T000752]
theorem t35Space_of_locallyOrderableSpace_of_regularSpace (X : Type*) [TopologicalSpace X]
    [LocallyOrderableSpace X] [RegularSpace X] :
    T35Space X := by
  classical
  have hord : ∀ x : X, ∃ U ∈ 𝓝 x, CompletelyRegularSpace U ∧ T2Space U := by
    intro x
    obtain ⟨U, hU, _⟩ := LocallyOrderableSpace.exists_nhds (X := X) x
    obtain ⟨_, _⟩ := OrderableSpace.exists_order (X := U)
    exact ⟨U, hU, inferInstance, inferInstance⟩
  have hT0 : T0Space X := by
    refine ⟨fun x y hxy => ?_⟩
    obtain ⟨U, hU, _, _⟩ := hord x
    have hyU : U ∈ 𝓝 y := hxy.nhds_eq ▸ hU
    have : Inseparable (⟨x, mem_of_mem_nhds hU⟩ : U) ⟨y, mem_of_mem_nhds hyU⟩ :=
      Topology.IsInducing.subtypeVal.inseparable_iff.1 hxy
    exact congrArg Subtype.val (this.eq)
  have hCR : CompletelyRegularSpace X := by
    refine ⟨?_⟩
    intro x C hC hxC
    obtain ⟨U, hU, hcr, -⟩ := hord x
    have hs : interior U ∩ Cᶜ ∈ 𝓝 x :=
      inter_mem (interior_mem_nhds.2 hU) (hC.isOpen_compl.mem_nhds hxC)
    obtain ⟨N, hN, hNc, hNs⟩ := exists_mem_nhds_isClosed_subset hs
    have hNU : N ⊆ interior U := fun y hy => (hNs hy).1
    have hNC : N ⊆ Cᶜ := fun y hy => (hNs hy).2
    have hxN : x ∈ interior N := mem_interior_iff_mem_nhds.2 hN
    have hK : IsClosed {u : U | u.1 ∉ interior N} :=
      isOpen_interior.isClosed_compl.preimage continuous_subtype_val
    obtain ⟨f, hf, hf0, hf1⟩ := hcr.completely_regular (⟨x, mem_of_mem_nhds hU⟩ : U)
      {u : U | u.1 ∉ interior N} hK (fun h => h hxN)
    let F : X → unitInterval := fun y => if h : y ∈ U then f ⟨y, h⟩ else 1
    have hF1 : ∀ y, y ∉ interior N → F y = 1 := by
      intro y hy
      by_cases h : y ∈ U
      · simp only [F, dif_pos h]; exact hf1 (show (⟨y, h⟩ : U) ∈ {u : U | u.1 ∉ interior N} from hy)
      · simp only [F, dif_neg h]
    refine ⟨F, ?_, ?_, fun y hy => hF1 y fun h => hNC (interior_subset h) hy⟩
    · rw [← continuousOn_univ]
      have hu : (univ : Set X) = interior U ∪ Nᶜ := by
        ext y; simp only [mem_univ, mem_union, mem_compl_iff, true_iff]
        by_cases h : y ∈ N
        · exact Or.inl (hNU h)
        · exact Or.inr h
      rw [hu]
      refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_interior hNc.isOpen_compl
      · rw [continuousOn_iff_continuous_restrict]
        have : (interior U).domRestrict F = f ∘ Set.inclusion interior_subset := by
          funext y
          simp only [domRestrict_apply, F, Function.comp, Set.inclusion,
            dif_pos (interior_subset y.2)]
        rw [this]
        exact hf.comp (continuous_inclusion interior_subset)
      · refine continuousOn_const.congr fun y hy => hF1 y fun h => hy (interior_subset h)
    · simp only [F, dif_pos (mem_of_mem_nhds hU)]; exact hf0
  exact @T35Space.mk X _ hT0 hCR

end PiBase
