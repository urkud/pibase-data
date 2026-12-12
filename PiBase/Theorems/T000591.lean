module

public import Mathlib
public import PiBase.Properties.HasGenericPoint

/-!
# T000591: Has a generic point ⇒ Contractible
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a generic point ⇒ Contractible -/
@[pibase topology T000591]
theorem contractibleSpace_of_hasGenericPoint (X : Type*) [TopologicalSpace X] [HasGenericPoint X] :
    ContractibleSpace X := by
  obtain ⟨p, hp⟩ := HasGenericPoint.exists_genericPoint (X := X)
  classical
  have hU : ∀ U : Set X, IsOpen U → U.Nonempty → p ∈ U := by
    rintro U hUo ⟨x, hx⟩
    have : x ∈ closure {p} := by rw [show closure {p} = univ from hp]; trivial
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 this U hUo hx
    rwa [mem_singleton_iff.1 hy'] at hy
  have hc : Continuous (fun q : unitInterval × X => if q.1 = 0 then q.2 else p) := by
    rw [continuous_def]
    intro U hUo
    by_cases hpU : p ∈ U
    · have : (fun q : unitInterval × X => if q.1 = 0 then q.2 else p) ⁻¹' U
          = ({t : unitInterval | t ≠ 0} ×ˢ univ) ∪ (univ ×ˢ U) := by
        ext ⟨t, x⟩
        by_cases ht : t = 0 <;> simp [ht, hpU]
      rw [this]
      exact (isOpen_ne.prod isOpen_univ).union (isOpen_univ.prod hUo)
    · have : U = ∅ := by
        by_contra hne
        exact hpU (hU U hUo (ne_empty_iff_nonempty.1 hne))
      subst this
      have : (fun q : unitInterval × X => if q.1 = 0 then q.2 else p) ⁻¹' (∅ : Set X) = ∅ := by
        simp
      rw [this]; exact isOpen_empty
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨p, ⟨⟨⟨_, hc⟩, ?_, ?_⟩⟩⟩
  · intro x; simp
  · intro x; have : (1 : unitInterval) ≠ 0 := by simp
    simp [this]

end PiBase
