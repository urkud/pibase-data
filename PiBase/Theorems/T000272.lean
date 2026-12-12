module

public import Mathlib
public import PiBase.Properties.KLindelofSpace

/-!
# T000272: Second countable ⇒ $k$-Lindelöf
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Second countable ⇒ $k$-Lindelöf -/
@[pibase topology T000272]
theorem kLindelofSpace_of_secondCountableTopology (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X] :
    KLindelofSpace X := by
  have h𝒩 : IsKNetwork (countableBasis X) := by
    intro K U hK hU hKU
    have hb := isBasis_countableBasis X
    have hcov : K ⊆ ⋃ B ∈ {B ∈ countableBasis X | B ⊆ U}, id B := by
      intro x hx
      obtain ⟨B, hB, hxB, hBU⟩ := hb.exists_subset_of_mem_open (hKU hx) hU
      exact mem_biUnion ⟨hB, hBU⟩ hxB
    obtain ⟨𝒩', h𝒩'sub, h𝒩'fin, hK𝒩'⟩ :=
      hK.elim_finite_subcover_image (fun B (hB : _ ∧ _) => hb.isOpen hB.1) hcov
    refine ⟨𝒩', fun B hB => (h𝒩'sub hB).1, h𝒩'fin, ?_, ?_⟩
    · simpa [sUnion_eq_biUnion] using hK𝒩'
    · exact sUnion_subset fun B hB => (h𝒩'sub hB).2
  have hc := countable_countableBasis X
  set 𝒩 := countableBasis X
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  let ℱ := {F : Set (Set X) | F.Finite ∧ F ⊆ 𝒩}
  have hF : ∀ F : {F ∈ ℱ | ∃ U ∈ 𝒰, ⋃₀ F ⊆ U}, ∃ U ∈ 𝒰, ⋃₀ (F : Set (Set X)) ⊆ U :=
    fun F => F.2.2
  choose f hf𝒰 hfsub using hF
  have : Countable {F ∈ ℱ | ∃ U ∈ 𝒰, ⋃₀ F ⊆ U} :=
    ((countable_ofPred_finite_subset hc).mono (sep_subset _ _)).to_subtype
  refine ⟨range f, range_subset_iff.2 hf𝒰, countable_range f, ?_, ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact h𝒰.1 _ (hf𝒰 F)
  · rintro ⟨F, hF⟩
    exact h𝒰.2.1 (hF ▸ hf𝒰 F)
  · intro K hK
    obtain ⟨U, hU, hKU⟩ := h𝒰.2.2 K hK
    obtain ⟨F, hF𝒩, hFfin, hKF, hFU⟩ := h𝒩 K U hK (h𝒰.1 U hU) hKU
    let F' : {F ∈ ℱ | ∃ U ∈ 𝒰, ⋃₀ F ⊆ U} := ⟨F, ⟨hFfin, hF𝒩⟩, U, hU, hFU⟩
    exact ⟨f F', mem_range_self _, hKF.trans (hfsub F')⟩

end PiBase
