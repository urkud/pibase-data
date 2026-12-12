module

public import Mathlib
public import PiBase.Properties.HasGroupTopology
public import PiBase.Properties.HasPartitionTopology
public import PiBase.Properties.HomogeneousSpace
public import PiBase.Lemmas.Group

/-!
# T000470: Partition topology ∧ Homogeneous ∧ ¬Empty ⇒ Has a group topology
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Partition topology ∧ Homogeneous ∧ ¬Empty ⇒ Has a group topology -/
@[pibase topology T000470]
theorem hasGroupTopology_of_hasPartitionTopology_of_homogeneousSpace_of_not_isEmpty (X : Type*)
    [TopologicalSpace X] [HasPartitionTopology X] [HomogeneousSpace X] (h : ¬IsEmpty X) :
    HasGroupTopology X := by
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 h
  have hcl : ∀ s : Set X, IsOpen s → IsClosed s := HasPartitionTopology.isClosed_of_isOpen
  have hopen : ∀ s : Set X, IsClosed s → IsOpen s := fun s hs ↦ by
    simpa using (hcl _ hs.isOpen_compl).isOpen_compl
  have hsymm : ∀ x z : X, z ∈ closure {x} → x ∈ closure {z} := fun x z hz ↦ by
    obtain ⟨_, h, rfl⟩ := mem_closure_iff.1 hz _ (hopen _ isClosed_closure)
      (subset_closure (mem_singleton z))
    exact h
  have heq : ∀ x z : X, z ∈ closure {x} → closure {z} = closure {x} := fun x z hz ↦
    Subset.antisymm (isClosed_closure.closure_subset_iff.2 (singleton_subset_iff.2 hz))
      (isClosed_closure.closure_subset_iff.2 (singleton_subset_iff.2 (hsymm x z hz)))
  -- open sets are unions of classes
  have hU : ∀ U : Set X, IsOpen U → ∀ x ∈ U, closure {x} ⊆ U := fun U hU x hx ↦
    (hcl U hU).closure_subset_iff.2 (singleton_subset_iff.2 hx)
  choose ψ hψ using fun x ↦ HomogeneousSpace.exists_homeomorph x₀ x
  have himg : ∀ x, ψ x '' closure {x₀} = closure {x} := fun x ↦ by
    rw [Homeomorph.image_closure, image_singleton, hψ]
  let Q := range fun x : X ↦ closure ({x} : Set X)
  let K := closure ({x₀} : Set X)
  choose r hr using fun C : Q ↦ C.2
  replace hr : ∀ C : Q, closure {r C} = C := hr
  let mk : X → Q := fun x ↦ ⟨closure {x}, mem_range_self x⟩
  have hrC : ∀ (C : Q) (y : X), y ∈ (C : Set X) ↔ closure {y} = C := fun C y ↦ by
    rw [← hr C]
    exact ⟨heq _ _, fun h ↦ h ▸ subset_closure (mem_singleton y)⟩
  have hψmem : ∀ (C : Q) (k : K), ψ (r C) k ∈ (C : Set X) := fun C k ↦ by
    rw [← hr C, ← himg]
    exact mem_image_of_mem _ k.2
  let tQ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have : IndiscreteTopology K := by
    refine IndiscreteTopology.of_forall_inseparable fun a b ↦ ?_
    rw [← Topology.IsInducing.subtypeVal.inseparable_iff, inseparable_iff_closure_eq,
      heq _ _ a.2, heq _ _ b.2]
  have : Nonempty Q := ⟨⟨_, x₀, rfl⟩⟩
  have : Nonempty K := ⟨⟨x₀, subset_closure rfl⟩⟩
  obtain ⟨gQ⟩ := nonempty_group_of_nonempty Q
  obtain ⟨gK⟩ := nonempty_group_of_nonempty K
  have : IsTopologicalGroup K :=
    { continuous_mul := continuous_of_indiscreteTopology
      continuous_inv := continuous_of_indiscreteTopology }
  have hmemK : ∀ x : X, (ψ (r (mk x))).symm x ∈ K := fun x ↦ by
    have hx : x ∈ ψ (r (mk x)) '' K := by
      rw [himg, hr]
      exact subset_closure rfl
    generalize ψ (r (mk x)) = φ at hx ⊢
    obtain ⟨k, hk, rfl⟩ := hx
    simpa using hk
  let e : X ≃ₜ Q × K :=
    { toFun := fun x ↦ (mk x, ⟨_, hmemK x⟩)
      invFun := fun p ↦ ψ (r p.1) p.2
      left_inv := fun x ↦ by simp
      right_inv := by
        rintro ⟨C, k⟩
        have hC : mk (ψ (r C) k) = C :=
          Subtype.ext ((hrC C _).1 (hψmem C k))
        refine Prod.ext hC (Subtype.ext ?_)
        simp only
        rw [hC, Homeomorph.symm_apply_apply]
      continuous_toFun := by
        refine Continuous.prodMk (continuous_discrete_rng.2 fun C ↦ ?_)
          continuous_of_indiscreteTopology
        have : mk ⁻¹' {C} = C := by
          ext y
          simp only [mem_preimage, mem_singleton_iff, hrC C y]
          exact Subtype.ext_iff
        rw [this, ← hr C]
        exact hopen _ isClosed_closure
      continuous_invFun := by
        refine continuous_def.2 fun U hUo ↦ ?_
        have : (fun p : Q × K ↦ ψ (r p.1) p.2) ⁻¹' U = Prod.fst ⁻¹' {C : Q | (C : Set X) ⊆ U} := by
          ext ⟨C, k⟩
          simp only [mem_preimage, mem_ofPred_eq]
          refine ⟨fun hk ↦ ?_, fun hC ↦ hC (hψmem C k)⟩
          rw [← (hrC C _).1 (hψmem C k)]
          exact hU U hUo _ hk
        rw [this]
        exact (isOpen_discrete _).preimage continuous_fst }
  exact HasGroupTopology.of_homeomorph e

end PiBase
