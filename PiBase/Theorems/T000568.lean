module

public import Mathlib
public import PiBase.Properties.AnticompactSpace
public import PiBase.Properties.DoorSpace

/-!
# T000568: Door ∧ Hyperconnected ⇒ Anticompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ∧ Hyperconnected ⇒ Anticompact -/
@[pibase topology T000568]
theorem anticompactSpace_of_doorSpace_of_preirreducibleSpace (X : Type*) [TopologicalSpace X]
    [DoorSpace X] [PreirreducibleSpace X] :
    AnticompactSpace X := by
  refine ⟨fun A hA => ?_⟩
  by_contra hinf
  have hAinf : A.Infinite := hinf
  have : Infinite A := hAinf.to_subtype
  let g : ℕ ↪ A := Infinite.natEmbedding A
  let B : Set X := range fun n => (g (2 * n) : X)
  let C : Set X := range fun n => (g (2 * n + 1) : X)
  have hgi : ∀ m n, (g m : X) = g n → m = n := fun m n h => g.injective (Subtype.ext h)
  have hBA : B ⊆ A := by rintro _ ⟨n, rfl⟩; exact (g _).2
  have hCA : C ⊆ A := by rintro _ ⟨n, rfl⟩; exact (g _).2
  have hBinf : B.Infinite := infinite_range_of_injective fun m n h => by
    have := hgi _ _ h; omega
  have hCinf : C.Infinite := infinite_range_of_injective fun m n h => by
    have := hgi _ _ h; omega
  have hBC : Disjoint B C := by
    rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
    have := hgi _ _ hn; omega
  -- if all subsets of `S ⊆ A` are closed then `S` is finite
  have key : ∀ S : Set X, S ⊆ A → S.Infinite → ¬ ∀ T ⊆ S, IsClosed T := by
    intro S hSA hSinf hall
    have hSc : IsCompact S := hA.of_isClosed_subset (hall S subset_rfl) hSA
    have hD : DiscreteTopology S := by
      refine discreteTopology_iff_forall_isClosed.2 fun T' => ?_
      have : T' = Subtype.val ⁻¹' (Subtype.val '' T') :=
        (Subtype.val_injective.preimage_image _).symm
      rw [this]
      exact (hall _ (by rintro _ ⟨y, -, rfl⟩; exact y.2)).preimage continuous_subtypeVal
    exact hSinf (hSc.finite hD.isDiscrete)
  have hnot : ∀ S : Set X, ¬ (∀ T ⊆ S, IsClosed T) → ∃ T ⊆ S, T.Nonempty ∧ IsOpen T := by
    intro S h
    push Not at h
    obtain ⟨T, hTS, hT⟩ := h
    rcases DoorSpace.isOpen_or_isClosed T with ho | hc
    · exact ⟨T, hTS, ne_empty_iff_nonempty.1 fun e => hT (e ▸ isClosed_empty), ho⟩
    · exact absurd hc hT
  by_cases hB : ∀ T ⊆ B, IsClosed T
  · exact key B hBA hBinf hB
  by_cases hC : ∀ T ⊆ C, IsClosed T
  · exact key C hCA hCinf hC
  obtain ⟨S, hSB, ⟨s, hs⟩, hSo⟩ := hnot B hB
  obtain ⟨T, hTC, ⟨t, ht⟩, hTo⟩ := hnot C hC
  obtain ⟨z, -, hzS, hzT⟩ := PreirreducibleSpace.isPreirreducible_univ (X := X) S T hSo hTo
    ⟨s, trivial, hs⟩ ⟨t, trivial, ht⟩
  exact (Set.disjoint_left.1 hBC (hSB hzS)) (hTC hzT)

end PiBase
