module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties.HasCofiniteTopology
public import PiBase.Properties.CountablyInfinite
public import PiBase.Properties.CountablyManySelfMaps
public import PiBase.Spaces.CofiniteNat

/-!
# Traits of `CofiniteNat` (S000015)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase.CofiniteNat

/-- Open sets of `CofiniteNat`: the empty set and the sets with finite complement. -/
theorem isOpen_iff {s : Set CofiniteNat} : IsOpen s ↔ s = ∅ ∨ sᶜ.Finite := by
  rw [WithTopology.isOpen_iff]
  change _ = ∅ ∨ (_ ⁻¹' s)ᶜ.Finite ↔ _
  rw [← preimage_compl, ← preimage_empty,
    (WithTopology.toTopology_surjective _).preimage_injective.eq_iff,
    WithTopology.preimage_toTopology, finite_image_iff (WithTopology.ofTopology_injective _).injOn]

/-- S000015 has P000138 false. -/
@[pibase_trait]
theorem not_countablyManySelfMaps : ¬CountablyManySelfMaps CofiniteNat := by
  classical
  rintro ⟨h⟩
  let g (S : Set ℕ) (n : ℕ) : ℕ := if n ∈ S then 2 * n + 1 else 2 * n
  have hg (S : Set ℕ) : Function.Injective (g S) := by
    intro a b hab
    simp only [g] at hab
    split_ifs at hab <;> omega
  let G (S : Set ℕ) (x : CofiniteNat) : CofiniteNat :=
    WithTopology.toTopology _ (g S x.ofTopology)
  have hG (S : Set ℕ) : Function.Injective (G S) :=
    (WithTopology.toTopology_injective _).comp ((hg S).comp (WithTopology.ofTopology_injective _))
  let F (S : Set ℕ) : C(CofiniteNat, CofiniteNat) :=
    ⟨G S, continuous_def.2 fun U hU ↦ by
      rw [isOpen_iff] at hU ⊢
      rcases hU with rfl | hU
      · exact .inl (preimage_empty)
      · exact .inr (by rw [← preimage_compl]; exact hU.preimage (hG S).injOn)⟩
  have hF : Function.Injective F := by
    intro S T hST
    ext n
    have := congrArg
      (fun f : C(CofiniteNat, CofiniteNat) ↦ (f (WithTopology.toTopology _ n)).ofTopology) hST
    simp only [F, G, g, ContinuousMap.coe_mk, WithTopology.ofTopology_toTopology] at this
    split_ifs at this with h1 h2 h2 <;> first | omega | simp_all
  obtain ⟨i, hi⟩ := h.exists_injective_nat
  exact Function.cantor_injective _ (hi.comp hF)

/-- S000015 has P000181. -/
@[pibase_trait]
theorem countablyInfinite : CountablyInfinite CofiniteNat where
  toCountable := Countable.of_equiv _ (WithTopology.equiv ℕ _).symm

/-- S000015 has P000222. -/
@[pibase_trait]
theorem hasCofiniteTopology : HasCofiniteTopology CofiniteNat := by
  refine ⟨TopologicalSpace.ext (funext fun s ↦ propext ?_)⟩
  rw [isOpen_iff]
  change _ ↔ (s.Nonempty → sᶜ.Finite)
  rw [← not_nonempty_iff_eq_empty, imp_iff_not_or]

end PiBase.CofiniteNat
