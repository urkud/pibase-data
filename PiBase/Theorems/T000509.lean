module

public import Mathlib
public import PiBase.Properties.FunctionallyHausdorffSpace
public import PiBase.Properties.HasCountableNetwork
public import PiBase.Properties.SubmetrizableSpace

/-!
# T000509: Functionally Hausdorff ∧ Has a countable network ⇒ Submetrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- The topology induced by an injective map to a metrizable space is metrizable. -/
theorem metrizableSpace_induced_of_injective {X Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y]
    (F : X → Y) (hF : Function.Injective F) : @MetrizableSpace X (.induced F ‹_›) :=
  letI : TopologicalSpace X := .induced F ‹_›
  (Topology.IsEmbedding.mk ⟨rfl⟩ hF).metrizableSpace

/-- Functionally Hausdorff ∧ Has a countable network ⇒ Submetrizable -/
@[pibase topology T000509]
theorem submetrizableSpace_of_functionallyHausdorffSpace_of_hasCountableNetwork (X : Type*)
    [TopologicalSpace X] [FunctionallyHausdorffSpace X] [HasCountableNetwork X] :
    SubmetrizableSpace X := by
  obtain ⟨𝒩, hnet, hc⟩ := HasCountableNetwork.exists_network (X := X)
  have : Countable 𝒩 := hc.to_subtype
  let good : 𝒩 × 𝒩 → C(X, unitInterval) → Prop := fun p f ↦
    (∀ a ∈ (p.1 : Set X), (f a : ℝ) < 1 / 2) ∧ ∀ b ∈ (p.2 : Set X), 1 / 2 < (f b : ℝ)
  have hex : ∀ p, ∃ f, (∃ g, good p g) → good p f := fun p ↦ by
    by_cases h : ∃ g, good p g
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨ContinuousMap.const X 0, fun h' ↦ absurd h' h⟩
  choose g hg using hex
  let F : X → (𝒩 × 𝒩 → unitInterval) := fun x p ↦ g p x
  have hF : Continuous F := continuous_pi fun p ↦ (g p).continuous
  have hinj : Function.Injective F := by
    intro x y hxy
    by_contra hne
    obtain ⟨f, hfx, hfy⟩ := FunctionallyHausdorffSpace.exists_continuousMap x y hne
    have ho₁ : IsOpen (f ⁻¹' {t | (t : ℝ) < 1 / 2}) :=
      (isOpen_lt continuous_subtypeVal continuous_const).preimage f.continuous
    have ho₂ : IsOpen (f ⁻¹' {t | 1 / 2 < (t : ℝ)}) :=
      (isOpen_lt continuous_const continuous_subtypeVal).preimage f.continuous
    obtain ⟨A, hA, hxA, hAs⟩ := hnet _ ho₁ x (by simp [hfx])
    obtain ⟨B, hB, hyB, hBs⟩ := hnet _ ho₂ y (by simp [hfy]; norm_num)
    have hgood := hg (⟨A, hA⟩, ⟨B, hB⟩) ⟨f, fun a ha ↦ hAs ha, fun b hb ↦ hBs hb⟩
    have h1 := hgood.1 x hxA
    have h2 := hgood.2 y hyB
    have : g (⟨A, hA⟩, ⟨B, hB⟩) x = g (⟨A, hA⟩, ⟨B, hB⟩) y := congrFun hxy _
    rw [this] at h1
    linarith
  exact ⟨.induced F inferInstance, continuous_iff_le_induced.mp hF,
    metrizableSpace_induced_of_injective F hinj⟩

end PiBase
