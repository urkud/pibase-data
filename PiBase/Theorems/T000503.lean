module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints

/-!
# T000503: Weakly locally compact ∧ $T_2$ ∧ Has points $G_\delta$ ⇒ First countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Weakly locally compact ∧ $T_2$ ∧ Has points $G_\delta$ ⇒ First countable -/
@[pibase topology T000503]
theorem firstCountableTopology_of_weaklyLocallyCompactSpace_of_t2Space_of_hasGDeltaPoints
    (X : Type*) [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [T2Space X] [HasGDeltaPoints X] :
    FirstCountableTopology X := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hUo, hU⟩ := (HasGDeltaPoints.isGδ_singleton x).eq_iInter_nat
  have hxU : ∀ n, U n ∈ 𝓝 x := fun n ↦
    (hUo n).mem_nhds (by have : x ∈ ⋂ n, U n := hU ▸ rfl; exact mem_iInter.mp this n)
  choose V hV hVU hVc using fun n ↦ local_compact_nhds (hxU n)
  let W : ℕ → Set X := fun n ↦ ⋂ k ∈ Iic n, V k
  have hW : ∀ n, W n ∈ 𝓝 x := fun n ↦ (biInter_mem (finite_Iic n)).mpr fun k _ ↦ hV k
  refine HasBasis.isCountablyGenerated (p := fun _ : ℕ ↦ True) (s := W) ⟨fun t ↦ ?_⟩
  refine ⟨fun ht ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset (hW n) hn⟩
  set O := interior t
  have hO : IsOpen O := isOpen_interior
  have hxO : x ∈ O := mem_interior_iff_mem_nhds.mpr ht
  have hs : IsCompact (V 0 \ O) := (hVc 0).diff hO
  have hdisj : Disjoint (V 0 \ O) (⋂ i, V i) := by
    rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
    rintro y ⟨⟨-, hyO⟩, hy⟩
    have : y ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ hVU n (mem_iInter.mp hy n)
    rw [← hU, mem_singleton_iff] at this
    exact hyO (this ▸ hxO)
  obtain ⟨u, hu⟩ := hs.elim_finite_subfamily_closed V (fun i ↦ (hVc i).isClosed) hdisj
  refine ⟨u.sup id, trivial, fun y hy ↦ interior_subset ?_⟩
  have hy' : ∀ k ≤ u.sup id, y ∈ V k := fun k hk ↦ mem_iInter₂.mp hy k hk
  by_contra hyO
  refine hu.ne_of_mem ⟨hy' 0 (Nat.zero_le _), hyO⟩ (mem_iInter₂.mpr fun i hi ↦ ?_) rfl
  exact hy' i (Finset.le_sup (f := id) hi)

end PiBase
