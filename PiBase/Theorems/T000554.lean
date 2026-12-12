module

public import Mathlib
public import PiBase.Properties.HereditarilyConnectedSpace
public import PiBase.Properties.SoberSpace
public import PiBase.Lemmas.HereditarilyConnected

/-!
# T000554: Hereditarily connected ∧ Compact ∧ Sober ∧ Alexandrov ⇒ Spectral
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Hereditarily connected ∧ Compact ∧ Sober ∧ Alexandrov ⇒ Spectral -/
@[pibase topology T000554]
theorem spectralSpace_of_hereditarilyConnectedSpace_of_compactSpace_of_soberSpace_of_alexandrovDiscrete
    (X : Type*) [TopologicalSpace X] [HereditarilyConnectedSpace X] [CompactSpace X]
    [SoberSpace X] [AlexandrovDiscrete X] :
    SpectralSpace X := by
  have hpre : PrespectralSpace X := ⟨isTopologicalBasis_of_isOpen_of_nhds (fun U hU ↦ hU.1)
    fun a U haU hU ↦ ⟨nhdsKer {a}, ⟨isOpen_nhdsKer, isCompact_singleton.nhdsKer⟩,
      subset_nhdsKer (mem_singleton a), nhdsKer_singleton_subset_iff_mem_nhds.2
        (hU.mem_nhds haU)⟩⟩
  have hqs : QuasiSeparatedSpace X := ⟨fun U V hU hUc hV hVc ↦ by
    rcases HereditarilyConnectedSpace.isOpen_total hU hV with h | h
    · rwa [inter_eq_left.2 h]
    · rwa [inter_eq_right.2 h]⟩
  exact {}

end PiBase
