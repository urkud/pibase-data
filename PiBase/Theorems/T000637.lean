module

public import Mathlib
public import PiBase.Properties.CutPointSpace

/-!
# T000637: Cut point space ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Cut point space ⇒ $T_0$ -/
@[pibase topology T000637]
theorem t0Space_of_cutPointSpace (X : Type*) [TopologicalSpace X] [CutPointSpace X] :
    T0Space X := by
  refine (t0Space_iff_inseparable X).2 fun x y hxy ↦ ?_
  by_contra hne
  have hyx : y ∈ ({x}ᶜ : Set X) := fun h ↦ hne h.symm
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → ({x}ᶜ : Set X) ⊆ u ∪ v →
      (({x}ᶜ : Set X) ∩ v).Nonempty → ¬ (({x}ᶜ : Set X) ∩ (u ∩ v)).Nonempty → y ∈ u → False := by
    intro u v hu hv hcov hv' hdisj hyu
    have hxu : x ∈ u := (hxy.mem_open_iff hu).2 hyu
    have hxv : x ∉ v := fun hxv ↦ hdisj ⟨y, hyx, hyu, (hxy.mem_open_iff hv).1 hxv⟩
    have hcov' : (univ : Set X) ⊆ u ∪ v := fun w _ ↦ by
      by_cases hw : w = x
      · exact Or.inl (hw ▸ hxu)
      · exact hcov hw
    obtain ⟨z, -, hzu, hzv⟩ := PreconnectedSpace.isPreconnected_univ u v hu hv hcov'
      ⟨x, mem_univ _, hxu⟩ (by obtain ⟨w, -, hw⟩ := hv'; exact ⟨w, mem_univ _, hw⟩)
    exact hdisj ⟨z, fun h ↦ hxv (h ▸ hzv), hzu, hzv⟩
  refine CutPointSpace.not_isPreconnected x fun u v hu hv hcov hu' hv' ↦ ?_
  by_contra hdisj
  rcases hcov hyx with h | h
  · exact key u v hu hv hcov hv' hdisj h
  · exact key v u hv hu (by rwa [union_comm]) hu' (by rwa [inter_comm v u]) h

end PiBase
