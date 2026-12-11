module

public import Mathlib
public import PiBase.Properties.ScatteredSpace

/-!
# T000169: Scattered ⇒ $T_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Scattered ⇒ $T_0$ -/
@[pibase topology T000169]
theorem t0Space_of_scatteredSpace (X : Type*) [TopologicalSpace X] [ScatteredSpace X] :
    T0Space X := by
  refine t0Space_iff_inseparable X |>.2 fun x y hxy ↦ ?_
  by_contra hne
  obtain ⟨z, hz, U, hU, hUS⟩ := ScatteredSpace.exists_isolated {x, y} (insert_nonempty x {y})
  have hzU : z ∈ U := (hUS.ge rfl).1
  rcases hz with rfl | rfl
  · have : y ∉ U := fun hy ↦ hne (by simpa using (hUS.le ⟨hy, by simp⟩).symm)
    exact this ((hxy.mem_open_iff hU).1 hzU)
  · have : x ∉ U := fun hx ↦ hne (by simpa using hUS.le ⟨hx, by simp⟩)
    exact this ((hxy.mem_open_iff hU).2 hzU)

end PiBase
