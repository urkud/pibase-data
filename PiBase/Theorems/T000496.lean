module

public import Mathlib
public import PiBase.Properties.GDeltaSpace
public import PiBase.Properties.HasSigmaLocallyFiniteNetwork

/-!
# T000496: Has a $\sigma$-locally finite network ∧ Regular ⇒ $G_\delta$ space
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a $\sigma$-locally finite network ∧ Regular ⇒ $G_\delta$ space -/
@[pibase topology T000496]
theorem gDeltaSpace_of_hasSigmaLocallyFiniteNetwork_of_regularSpace (X : Type*)
    [TopologicalSpace X] [HasSigmaLocallyFiniteNetwork X] [RegularSpace X] :
    GDeltaSpace X := by
  obtain ⟨𝒩, hnet, 𝒩ₙ, h𝒩, hlf⟩ := HasSigmaLocallyFiniteNetwork.exists_network (X := X)
  refine ⟨fun F hF ↦ ?_⟩
  let ι : ℕ → Type _ := fun n ↦ {N : Set X // N ∈ 𝒩ₙ n ∧ closure N ⊆ Fᶜ}
  let A : ℕ → Set X := fun n ↦ ⋃ N : ι n, closure N.1
  have hA : ∀ n, IsClosed (A n) := by
    intro n
    have h : LocallyFinite fun N : ι n ↦ N.1 :=
      (hlf n).comp_injective (g := fun N : ι n ↦ (⟨N.1, N.2.1⟩ : 𝒩ₙ n))
        fun a b hab ↦ Subtype.ext (congrArg Subtype.val hab :)
    exact h.closure.isClosed_iUnion fun _ ↦ isClosed_closure
  have hcov : Fᶜ = ⋃ n, A n := by
    refine Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun n ↦ iUnion_subset fun N ↦ N.2.2)
    obtain ⟨V, hV, hVc, hVF⟩ := exists_mem_nhds_isClosed_subset (hF.isOpen_compl.mem_nhds hx)
    obtain ⟨N, hN, hxN, hNV⟩ := hnet _ isOpen_interior x (mem_interior_iff_mem_nhds.mpr hV)
    rw [h𝒩, mem_iUnion] at hN
    obtain ⟨n, hn⟩ := hN
    have hcl : closure N ⊆ Fᶜ :=
      (closure_minimal (hNV.trans interior_subset) hVc).trans hVF
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨N, hn, hcl⟩, subset_closure hxN⟩⟩
  have hF' : F = ⋂ n, (A n)ᶜ := by
    rw [← compl_iUnion, ← hcov, compl_compl]
  rw [hF']
  exact IsGδ.iInter_of_isOpen fun n ↦ (hA n).isOpen_compl

end PiBase
