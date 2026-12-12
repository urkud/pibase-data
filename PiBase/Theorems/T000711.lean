module

public import Mathlib
public import PiBase.Properties.DevelopableSpace

/-!
# T000711: Developable ⇒ $R_0$
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Developable ⇒ $R_0$ -/
@[pibase topology T000711]
theorem r0Space_of_developableSpace (X : Type*) [TopologicalSpace X] [DevelopableSpace X] :
    R0Space X := by
  obtain ⟨𝒰, hcov, hbasis⟩ := DevelopableSpace.exists_development (X := X)
  refine ⟨⟨fun x y h => ?_⟩⟩
  rw [specializes_iff_forall_open]
  intro s hs hxs
  obtain ⟨n, -, hn⟩ := (hbasis x).mem_iff.1 (hs.mem_nhds hxs)
  have hy : y ∈ ⋃₀ 𝒰 n := by rw [(hcov n).2]; exact mem_univ _
  obtain ⟨U, hU, hyU⟩ := hy
  exact hn ⟨U, ⟨hU, h.mem_open ((hcov n).1 U hU) hyU⟩, hyU⟩

end PiBase
