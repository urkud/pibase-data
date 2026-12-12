module

public import Mathlib
public import PiBase.Lemmas.AlmostDiscrete
public import PiBase.Properties.AlmostDiscreteSpace

/-!
# T000606: Almost discrete ∧ Compact ⇒ Spectral
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ Compact ⇒ Spectral -/
@[pibase topology T000606]
theorem spectralSpace_of_almostDiscreteSpace_of_compactSpace (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] [CompactSpace X] :
    SpectralSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  -- compact sets avoiding `p` are finite
  have F1 : ∀ S : Set X, IsCompact S → p ∉ S → S.Finite := by
    intro S hS hpS
    obtain ⟨b, hbS, hbf, hsub⟩ := hS.elim_finite_subcover_image (b := S) (c := fun i => {i})
      (fun i hi => hiso i (fun h => hpS (h ▸ hi)))
      (by intro x hx; simp only [mem_iUnion]; exact ⟨x, hx, rfl⟩)
    refine hbf.subset fun x hx => ?_
    have hsub' := hsub hx
    simp only [mem_iUnion, mem_singleton_iff] at hsub'
    obtain ⟨i, hi, rfl⟩ := hsub'
    exact hi
  have F2 : ∀ W : Set X, IsOpen W → p ∈ W → Wᶜ.Finite := fun W hW hpW =>
    F1 _ hW.isClosed_compl.isCompact (by simpa using hpW)
  have F3 : ∀ W : Set X, IsOpen W → p ∈ W → IsCompact W := by
    intro W hW hpW
    rw [isCompact_iff_ultrafilter_le_nhds]
    intro f hf
    by_cases hfp : (f : Filter X) ≤ 𝓝 p
    · exact ⟨p, hpW, hfp⟩
    · rw [Filter.le_def] at hfp
      push Not at hfp
      obtain ⟨U, hU, hUf⟩ := hfp
      have hUc : Uᶜ ∈ f := Ultrafilter.compl_mem_iff_notMem.2 hUf
      obtain ⟨W', hW'U, hW'o, hpW'⟩ := mem_nhds_iff.1 hU
      have hfin : Uᶜ.Finite := (F2 W' hW'o hpW').subset (compl_subset_compl.2 hW'U)
      obtain ⟨x, -, hx⟩ := Ultrafilter.eq_pure_of_finite_mem hfin hUc
      have hxW : x ∈ W := by
        have : W ∈ f := by simpa using hf
        rw [hx] at this; exact this
      exact ⟨x, hxW, by rw [hx]; exact pure_le_nhds x⟩
  have hT0 := t0Space_of_isOpen_singleton_of_ne p hiso
  have hQS := quasiSober_of_isOpen_singleton_of_ne p hiso
  have hQSep : QuasiSeparatedSpace X := by
    refine ⟨fun U V hU hUc hV hVc => ?_⟩
    by_cases hpU : p ∈ U
    · by_cases hpV : p ∈ V
      · exact F3 _ (hU.inter hV) ⟨hpU, hpV⟩
      · exact ((F1 V hVc hpV).subset inter_subset_right).isCompact
    · exact ((F1 U hUc hpU).subset inter_subset_left).isCompact
  have hPre : PrespectralSpace X := by
    refine ⟨isTopologicalBasis_of_isOpen_of_nhds (fun u hu => hu.1) ?_⟩
    intro a u ha hu
    by_cases hap : a = p
    · subst hap; exact ⟨u, ⟨hu, F3 u hu ha⟩, ha, subset_rfl⟩
    · exact ⟨{a}, ⟨hiso a hap, isCompact_singleton⟩, rfl, singleton_subset_iff.2 ha⟩
  have : CompactSpace X := inferInstance
  exact { }

end PiBase
