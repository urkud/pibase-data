module

public import Mathlib
public import PiBase.Lemmas.Arc
public import PiBase.Properties.ArcConnectedSpace
public import PiBase.Properties.PrepathConnectedSpace
public import PiBase.Properties.WeakHausdorffSpace
public import PiBase.Theorems.T000229

/-!
# T000240: Path connected ∧ Weak Hausdorff ⇒ Arc connected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Path connected ∧ Weak Hausdorff ⇒ Arc connected -/
@[pibase topology T000240]
theorem arcConnectedSpace_of_prepathConnectedSpace_of_weakHausdorffSpace (X : Type*)
    [TopologicalSpace X] [PrepathConnectedSpace X] [WeakHausdorffSpace X] :
    ArcConnectedSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨γ⟩ := PrepathConnectedSpace.joined x y
  -- The range of `γ` is Hausdorff.
  let Y := range γ
  have : T2Space Y := by
    refine ⟨fun p q hpq ↦ ?_⟩
    let u : C(ULift unitInterval, X) := ⟨fun t ↦ γ t.down, γ.continuous.comp continuous_uliftDown⟩
    obtain ⟨W, Z, hW, hZ, hpW, hqZ, hWZ⟩ :=
      exists_open_separating u (fun h ↦ hpq (Subtype.ext h))
    refine ⟨Subtype.val ⁻¹' W, Subtype.val ⁻¹' Z, hW.preimage continuous_subtypeVal,
      hZ.preimage continuous_subtypeVal, hpW, hqZ, disjoint_left.2 ?_⟩
    rintro ⟨_, t, rfl⟩ h₁ h₂
    exact hWZ ⟨t⟩ h₁ h₂
  let γ' : Path (⟨x, 0, γ.source⟩ : Y) ⟨y, 1, γ.target⟩ :=
    { toFun := fun t ↦ ⟨γ t, t, rfl⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  obtain ⟨β, hβ, -⟩ := exists_arc_of_path γ' (fun h ↦ hxy (congrArg Subtype.val h))
  exact ⟨β.map continuous_subtypeVal, IsEmbedding.subtypeVal.comp hβ⟩

end PiBase
