module

public import Mathlib
public import PiBase.Lemmas.WSpace
public import PiBase.Properties.WSpace

/-!
# T000474: W-space ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- W-space ⇒ Fréchet Urysohn -/
@[pibase topology T000474]
theorem frechetUrysohnSpace_of_wSpace (X : Type*) [TopologicalSpace X] [WSpace X] :
    FrechetUrysohnSpace X := by
  refine ⟨fun A x hx ↦ ?_⟩
  obtain ⟨σ, hσ, hwin⟩ := WSpace.exists_strategy x
  have hne : ∀ n h, (σ n h ∩ A).Nonempty := fun n h ↦ mem_closure_iff_nhds.1 hx _ (hσ n h)
  choose c hc using hne
  obtain ⟨y, hy⟩ := exists_seq_eq_fin c
  have hyA : ∀ n, y n ∈ σ n (fun i ↦ y i) ∩ A := fun n ↦ hy n ▸ hc n _
  exact ⟨y, fun n ↦ (hyA n).2, hwin y fun n ↦ (hyA n).1⟩

end PiBase
