module

public import Mathlib
public import PiBase.Properties.SequentiallyDiscreteSpace
public import PiBase.Properties.TotallyPathDisconnectedSpace

/-!
# T000305: Sequentially discrete ⇒ Totally path disconnected
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Sequentially discrete ⇒ Totally path disconnected -/
@[pibase topology T000305]
theorem totallyPathDisconnectedSpace_of_sequentiallyDiscreteSpace (X : Type*) [TopologicalSpace X]
    [SequentiallyDiscreteSpace X] :
    TotallyPathDisconnectedSpace X := by
  refine ⟨fun γ s t ↦ ?_⟩
  suffices h : IsLocallyConstant γ from h.apply_eq_of_preconnectedSpace s t
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t₀
  rw [eventually_iff_seq_eventually]
  intro x hx
  set u : ℕ → unitInterval := fun n ↦ if Even n then x (n / 2) else t₀
  have hu : Tendsto u atTop (𝓝 t₀) := by
    rw [tendsto_atTop']
    intro W hW
    obtain ⟨M, hM⟩ := (tendsto_atTop'.1 hx) W hW
    refine ⟨2 * M, fun n hn ↦ ?_⟩
    by_cases he : Even n
    · simp only [u, he, ite_true]
      exact hM _ (by omega)
    · simp only [u, he, ite_false]
      exact mem_of_mem_nhds hW
  obtain ⟨y, hy⟩ := SequentiallyDiscreteSpace.eventually_eq _ _
    (γ.continuous.tendsto t₀ |>.comp hu)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hy
  have hodd : γ t₀ = y := by
    have := hN (2 * N + 1) (by omega)
    simpa [u, Function.comp, show ¬Even (2 * N + 1) by simp] using this
  refine eventually_atTop.2 ⟨N, fun m hm ↦ ?_⟩
  have := hN (2 * m) (by omega)
  simp only [Function.comp, u, even_two_mul, ite_true] at this
  rw [hodd, ← this]
  congr 2
  omega

end PiBase
