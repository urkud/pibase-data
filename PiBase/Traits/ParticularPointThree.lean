module

public import Mathlib
public import PiBase.Meta
public import PiBase.Properties
public import PiBase.Spaces.ParticularPointThree

/-!
# Traits of `ParticularPointThree` (S000007)
-/

@[expose] public section

open Set Filter Topology TopologicalSpace Cardinal

namespace PiBase.ParticularPointThree

/-- S000007 has P000175. -/
@[pibase_trait]
theorem cardinalityGeThree : CardinalityGeThree ParticularPointThree :=
  ⟨by rw [mk_congr (WithTopology.equiv (Fin 3) _)]; simp⟩

/-- S000007 has P000176 false. -/
@[pibase_trait]
theorem not_cardinalityGeFour : ¬CardinalityGeFour ParticularPointThree := by
  rintro ⟨h⟩
  rw [mk_congr (WithTopology.equiv (Fin 3) _)] at h
  simp at h
  norm_num at h

/-- S000007 has P000040 false. -/
@[pibase_trait]
theorem not_ultraconnectedSpace :
    ¬UltraconnectedSpace ParticularPointThree := by
  intro h
  have hc (i : Fin 3) (hi : i ≠ 0) :
      IsClosed ({WithTopology.toTopology _ i} : Set ParticularPointThree) := by
    rw [WithTopology.isClosed_iff]
    exact @IsClosed.mk _ (particularPointTopology 0) _
      (Or.inr fun h0 ↦ hi (WithTopology.toTopology_injective _ h0).symm)
  obtain ⟨x, hx1, hx2⟩ := h.inter_nonempty _ _ (hc 1 (by decide)) (hc 2 (by decide))
    (singleton_nonempty _) (singleton_nonempty _)
  rw [mem_singleton_iff] at hx1 hx2
  exact absurd (WithTopology.toTopology_injective _ (hx1.symm.trans hx2)) (by decide)

end PiBase.ParticularPointThree
