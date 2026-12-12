module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.StronglyKCSpace

/-!
# T000607: Almost discrete ∧ $T_1$ ⇒ Strongly KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Almost discrete ∧ $T_1$ ⇒ Strongly KC -/
@[pibase topology T000607]
theorem stronglyKCSpace_of_almostDiscreteSpace_of_t1Space (X : Type*) [TopologicalSpace X]
    [AlmostDiscreteSpace X] [T1Space X] :
    StronglyKCSpace X := by
  obtain ⟨p, hp, hiso⟩ := AlmostDiscreteSpace.exists_point (X := X)
  refine ⟨fun K hK => ?_⟩
  by_cases hpK : p ∈ K
  · rw [← isOpen_compl_iff]
    have : Kᶜ = ⋃ x ∈ Kᶜ, ({x} : Set X) := (biUnion_of_singleton Kᶜ).symm
    rw [this]
    exact isOpen_biUnion fun x hx => hiso x (fun h => hx (h ▸ hpK))
  · suffices hfin : K.Finite from hfin.isClosed
    by_contra hinf
    have hinf' : K.Infinite := hinf
    let e : ℕ ↪ K := hinf'.natEmbedding
    let u : ℕ → X := fun n => (e n : X)
    have hu : Function.Injective u := fun a b h => e.injective (Subtype.ext h)
    have : (map u atTop).NeBot := map_neBot
    have : (map u atTop).IsCountablyGenerated := inferInstance
    obtain ⟨a, haK, ha⟩ := hK (f := map u atTop) (by
      rw [le_principal_iff]
      exact mem_map.2 (Eventually.of_forall fun n => (e n).2))
    have hap : a ≠ p := fun h => hpK (h ▸ haK)
    have h1 : MapClusterPt a atTop u := ha
    rw [mapClusterPt_iff_frequently] at h1
    have h2 := h1 {a} ((hiso a hap).mem_nhds rfl)
    rw [Nat.frequently_atTop_iff_infinite] at h2
    apply h2
    refine Set.Subsingleton.finite fun m hm n hn => hu ?_
    simp only [mem_ofPred_eq, mem_singleton_iff] at hm hn
    rw [hm, hn]

end PiBase
