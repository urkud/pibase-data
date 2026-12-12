module

public import Mathlib
public import PiBase.Lemmas.Connected
public import PiBase.Properties.BiconnectedSpace
public import PiBase.Properties.InjectivelyPathConnectedSpace

/-!
# T000094: Injectively path connected ∧ Has multiple points ⇒ ¬Biconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Injectively path connected ∧ Has multiple points ⇒ ¬Biconnected -/
@[pibase topology T000094]
theorem not_biconnectedSpace_of_injectivelyPathConnectedSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [InjectivelyPathConnectedSpace X] [Nontrivial X] :
    ¬BiconnectedSpace X := by
  intro hX
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨γ, hγ⟩ := InjectivelyPathConnectedSpace.exists_path x y hxy
  have hinj : InjOn γ.extend (Icc 0 1) := fun s hs t ht hst ↦ by
    rw [γ.extend_apply hs, γ.extend_apply ht] at hst
    exact congrArg Subtype.val (hγ hst)
  set Y := γ.extend '' Icc 0 (1 / 3)
  set C := connectedComponentIn Yᶜ y
  have hY : IsPreconnected Y := isPreconnected_Icc.image _ γ.continuous_extend.continuousOn
  have hZ : γ.extend '' Ioc (1 / 3) 1 ⊆ C := by
    refine (isPreconnected_Ioc.image _ γ.continuous_extend.continuousOn).subset_connectedComponentIn
      ⟨1, ⟨by norm_num, le_rfl⟩, γ.extend_one⟩ ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hts⟩
    have := hinj ⟨ht.1, ht.2.trans (by norm_num)⟩ ⟨hs.1.le.trans' (by norm_num), hs.2⟩ hts
    linarith [ht.2, hs.1]
  refine hX.not_partition Cᶜ C disjoint_compl_left (compl_union_self C)
    (isPreconnected_compl_connectedComponentIn (Y := Y) ⟨x, 0, by norm_num, γ.extend_zero⟩ hY y)
    isPreconnected_connectedComponentIn ?_ ?_
  · have hYC : Y ⊆ Cᶜ := fun p hp hpC ↦ connectedComponentIn_subset _ _ hpC hp
    refine ⟨γ.extend 0, hYC ⟨0, by norm_num, rfl⟩, γ.extend (1 / 3),
      hYC ⟨1 / 3, by norm_num, rfl⟩, fun h ↦ ?_⟩
    have := hinj (by norm_num) (by norm_num) h
    norm_num at this
  · refine ⟨γ.extend (1 / 2), hZ ⟨1 / 2, by norm_num, rfl⟩, γ.extend 1,
      hZ ⟨1, by norm_num, rfl⟩, fun h ↦ ?_⟩
    have := hinj (by norm_num) (by norm_num) h
    norm_num at this

end PiBase
