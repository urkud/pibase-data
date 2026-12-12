module

public import Mathlib
public import PiBase.Properties.KOmega1Space

/-!
# T000322: $k_{\omega,1}$-space ∧ $T_1$ ∧ First countable ⇒ Weakly locally compact
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- $k_{\omega,1}$-space ∧ $T_1$ ∧ First countable ⇒ Weakly locally compact -/
@[pibase topology T000322]
theorem weaklyLocallyCompactSpace_of_kOmega1Space_of_t1Space_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [KOmega1Space X] [T1Space X] [FirstCountableTopology X] :
    WeaklyLocallyCompactSpace X := by
  obtain ⟨K, hmono, hK, hcov, hcoh⟩ := KOmega1Space.exists_seq (X := X)
  refine ⟨fun x ↦ ?_⟩
  by_contra hx
  push Not at hx
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hu : ∀ n, ∃ y ∈ B n, y ∉ K n := fun n ↦ by
    by_contra h
    push Not at h
    exact hx (K n) (hK n) (mem_of_superset (hB.mem n) h)
  choose u huB huK using hu
  obtain ⟨_, ⟨m₀, rfl⟩, hxm₀⟩ := (sUnion_eq_univ_iff.1 hcov) x
  set D := range fun k ↦ u (k + m₀) with hD
  have hDc : IsClosed D := by
    refine hcoh.isClosed_iff.2 ?_
    rintro _ ⟨m, rfl⟩
    have hfin : (D ∩ K m).Finite := by
      refine ((finite_Iio m).image u).subset ?_
      rintro _ ⟨⟨k, rfl⟩, hk⟩
      refine ⟨k + m₀, ?_, rfl⟩
      by_contra hlt
      exact huK _ (hmono (not_lt.1 hlt) hk)
    have : ((↑) ⁻¹' D : Set (K m)).Finite :=
      (hfin.preimage Subtype.val_injective.injOn).subset fun y hy ↦ ⟨hy, y.2⟩
    exact this.isClosed
  have htend : Tendsto (fun k ↦ u (k + m₀)) atTop (𝓝 x) :=
    (hB.tendsto huB).comp (tendsto_add_atTop_nat m₀)
  obtain ⟨k, hk⟩ := hDc.mem_of_tendsto htend (Eventually.of_forall fun k ↦ ⟨k, rfl⟩)
  exact huK _ (hk ▸ hmono (Nat.le_add_left m₀ k) hxm₀)

end PiBase
