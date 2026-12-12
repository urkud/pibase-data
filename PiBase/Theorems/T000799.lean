module

public import Mathlib
public import PiBase.Lemmas.Cofinite
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Properties.SubparacompactSpace

/-!
# T000799: Has a cofinite topology ∧ Subparacompact ⇒ Countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a cofinite topology ∧ Subparacompact ⇒ Countable -/
@[pibase topology T000799]
theorem countable_of_hasCofiniteTopology_of_subparacompactSpace (X : Type*) [TopologicalSpace X]
    [HasCofiniteTopology X] [SubparacompactSpace X] :
    Countable X := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x0⟩⟩
  · infer_instance
  by_cases hfin : Finite X
  · infer_instance
  have hinf : Infinite X := not_finite_iff_infinite.1 hfin
  have hopen : ∀ s : Set X, IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := fun s => HasCofiniteTopology.isOpen_iff'
  obtain ⟨𝒱, hcov, hcl, href, 𝒱ₙ, hV, hd⟩ := SubparacompactSpace.exists_refinement
    (X := X) (range fun p : X => ({p}ᶜ : Set X))
    ⟨by
      rintro _ ⟨p, rfl⟩
      exact (hopen _).2 (Or.inr (by simp)), by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨p, hp⟩ := exists_ne x
      exact ⟨{p}ᶜ, ⟨p, rfl⟩, hp.symm⟩⟩
  have hfinV : ∀ V ∈ 𝒱, V.Finite := by
    intro V hVm
    obtain ⟨_, ⟨p, rfl⟩, hsub⟩ := href V hVm
    have := (hopen Vᶜ).1 (isOpen_compl_iff.2 (hcl V hVm))
    rcases this with h | h
    · have hu : V = univ := by simpa using h
      exact absurd rfl ((hu ▸ hsub) (mem_univ p))
    · simpa using h
  have hfinn : ∀ n, (𝒱ₙ n).Finite := by
    intro n
    obtain ⟨U, hU, hsing⟩ := hd n x0
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU
    have hWc : Wᶜ.Finite := ((hopen W).1 hWo).resolve_left (fun h => by rw [h] at hxW; exact hxW)
    have h1 : {A : Set X | A ⊆ Wᶜ}.Finite := hWc.finite_subsets
    have h2 : {A ∈ 𝒱ₙ n | (A ∩ U).Nonempty}.Subsingleton := by
      intro A hA B hB
      exact congrArg Subtype.val (hsing (x := ⟨A, hA.1⟩) (y := ⟨B, hB.1⟩) hA.2 hB.2)
    refine (h1.union h2.finite).subset fun A hA => ?_
    by_cases hne : (A ∩ U).Nonempty
    · exact Or.inr ⟨hA, hne⟩
    · refine Or.inl fun a ha haW => hne ⟨a, ha, hWU haW⟩
  have hc : 𝒱.Countable := by
    rw [hV]
    exact countable_iUnion fun n => (hfinn n).countable
  have : (univ : Set X).Countable := by
    rw [← hcov]
    exact hc.sUnion fun V hV => (hfinV V hV).countable
  exact countable_univ_iff.1 this
end PiBase
