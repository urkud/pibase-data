module

public import Mathlib
public import PiBase.Properties.HemicompactSpace
public import PiBase.Properties.KMengerSpace

/-!
# T000374: $T_1$ ∧ First countable ∧ $k$-Menger ⇒ Hemicompact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $T_1$ ∧ First countable ∧ $k$-Menger ⇒ Hemicompact -/
@[pibase topology T000374]
theorem hemicompactSpace_of_t1Space_of_firstCountableTopology_of_kMengerSpace (X : Type*)
    [TopologicalSpace X] [T1Space X] [FirstCountableTopology X] [KMengerSpace X] :
    HemicompactSpace X := by
  -- Step 1: every point has a compact neighborhood.
  have hloc : ∀ p : X, ∃ L, IsCompact L ∧ L ∈ 𝓝 p := by
    by_contra! h
    obtain ⟨p, hp⟩ := h
    obtain ⟨B, hB⟩ := (𝓝 p).exists_antitone_basis
    have hBn : ∀ n, ∀ L, IsCompact L → ¬ B n ⊆ L := fun n L hL hBL ↦
      hp L hL (mem_of_superset (hB.mem n) hBL)
    let 𝒰 : ℕ → Set (Set X) := fun n ↦ (fun x ↦ {x}ᶜ) '' B n
    have h𝒰 : ∀ n, IsKCover (𝒰 n) := by
      intro n
      refine ⟨?_, ?_, fun K hK ↦ ?_⟩
      · rintro _ ⟨x, -, rfl⟩
        exact isOpen_compl_singleton
      · rintro ⟨x, -, hx : {x}ᶜ = univ⟩
        have : x ∈ ({x}ᶜ : Set X) := hx ▸ mem_univ x
        exact this rfl
      · obtain ⟨x, hxB, hxK⟩ := not_subset.1 (hBn n K hK)
        exact ⟨{x}ᶜ, ⟨x, hxB, rfl⟩, subset_compl_singleton_iff.2 hxK⟩
    obtain ⟨𝒱, h𝒱, hk⟩ := KMengerSpace.selection 𝒰 h𝒰
    let S := {x | ∃ n, x ∈ B n ∧ {x}ᶜ ∈ 𝒱 n}
    have hinj : ∀ s : Set X, InjOn (fun x : X ↦ ({x}ᶜ : Set X)) s := fun s x _ y _ hxy ↦
      singleton_eq_singleton_iff.1 (compl_inj_iff.1 hxy)
    have hSfin : ∀ m, (S \ B m).Finite := by
      intro m
      refine (finite_iUnion fun n : Fin m ↦ (h𝒱 n).2.preimage (hinj _)).subset ?_
      rintro x ⟨⟨n, hxn, hn⟩, hxm⟩
      have hnm : n < m := by
        by_contra! hmn
        exact hxm (hB.antitone hmn hxn)
      exact mem_iUnion.2 ⟨⟨n, hnm⟩, hn⟩
    have hc : IsCompact (insert p S) := by
      rw [isCompact_iff_ultrafilter_le_nhds]
      intro f hf
      by_cases hpf : ↑f ≤ 𝓝 p
      · exact ⟨p, mem_insert _ _, hpf⟩
      rw [hB.1.ge_iff] at hpf
      push Not at hpf
      obtain ⟨m, -, hm⟩ := hpf
      have h1 : (B m)ᶜ ∈ f := Ultrafilter.compl_mem_iff_notMem.2 hm
      have h2 : S \ B m ∈ f := by
        refine mem_of_superset (inter_mem (le_principal_iff.1 hf) h1) ?_
        rintro x ⟨hx | hx, hxm⟩
        · exact absurd (hx ▸ mem_of_mem_nhds (hB.mem m)) hxm
        · exact ⟨hx, hxm⟩
      obtain ⟨x, hx, hfx⟩ := (hSfin m).isCompact.ultrafilter_le_nhds f (le_principal_iff.2 h2)
      exact ⟨x, mem_insert_of_mem _ hx.1, hfx⟩
    obtain ⟨V, hV, hcV⟩ := hk.2.2 _ hc
    obtain ⟨n, hn⟩ := mem_iUnion.1 hV
    obtain ⟨x, hxB, rfl⟩ := (h𝒱 n).1 hn
    exact hcV (mem_insert_of_mem _ ⟨n, hxB, hn⟩) rfl
  -- Step 2: countably many compact sets swallow all compact sets.
  have : WeaklyLocallyCompactSpace X := ⟨hloc⟩
  let 𝒲 := {W : Set X | IsOpen W ∧ ∃ L, IsCompact L ∧ W ⊆ L}
  by_cases hu : univ ∈ 𝒲
  · obtain ⟨-, L, hL, hLu⟩ := hu
    exact ⟨⟨fun _ ↦ L, fun _ ↦ hL, fun C _ ↦ ⟨0, (subset_univ C).trans hLu⟩⟩⟩
  have h𝒲 : IsKCover 𝒲 := by
    refine ⟨fun W hW ↦ hW.1, hu, fun K hK ↦ ?_⟩
    obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
    exact ⟨interior K', ⟨isOpen_interior, K', hK', interior_subset⟩, hKK'⟩
  obtain ⟨𝒱, h𝒱, hk⟩ := KMengerSpace.selection (fun _ ↦ 𝒲) fun _ ↦ h𝒲
  have hL : ∀ W, ∃ L, IsCompact L ∧ (W ∈ 𝒲 → W ⊆ L) := by
    intro W
    by_cases hW : W ∈ 𝒲
    · obtain ⟨-, L, hL, hWL⟩ := hW
      exact ⟨L, hL, fun _ ↦ hWL⟩
    · exact ⟨∅, isCompact_empty, fun h ↦ (hW h).elim⟩
  choose L hLc hWL using hL
  refine ⟨⟨fun n ↦ ⋃ W ∈ 𝒱 n, L W, fun n ↦ (h𝒱 n).2.isCompact_biUnion fun W _ ↦ hLc W,
    fun C hC ↦ ?_⟩⟩
  obtain ⟨W, hW, hCW⟩ := hk.2.2 C hC
  obtain ⟨n, hn⟩ := mem_iUnion.1 hW
  exact ⟨n, hCW.trans ((hWL W ((h𝒱 n).1 hn)).trans (subset_biUnion_of_mem hn))⟩

end PiBase
