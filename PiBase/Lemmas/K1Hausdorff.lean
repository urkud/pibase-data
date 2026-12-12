module

public import Mathlib
public import PiBase.Properties.K1HausdorffSpace

/-!
# Lemmas about $k_1$-Hausdorff spaces
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a $k_1$-Hausdorff space, every compact subspace is Hausdorff. -/
theorem K1HausdorffSpace.t2Space_of_isCompact {X : Type*} [TopologicalSpace X]
    [K1HausdorffSpace X] {K : Set X} (hK : IsCompact K) : T2Space K := by
  have hc := K1HausdorffSpace.isClosed _ (hK.prod hK)
  let φ : K × K → ↥(K ×ˢ K) := fun p ↦ ⟨((p.1 : X), (p.2 : X)), p.1.2, p.2.2⟩
  have hφ : Continuous φ := by fun_prop
  rw [t2_iff_isClosed_diagonal]
  convert hc.preimage hφ using 1
  ext ⟨a, b⟩
  simp [φ, Subtype.ext_iff]

end PiBase
