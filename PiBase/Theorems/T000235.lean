module

public import Mathlib
public import PiBase.Properties.StronglyKCSpace
public import PiBase.Properties.USSpace

/-!
# T000235: Sequential ∧ US ⇒ Strongly KC
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a sequential US $T_1$ space, a convergent sequence together with its limit is closed. -/
lemma isClosed_insert_range {X : Type*} [TopologicalSpace X] [SequentialSpace X] [USSpace X]
    [T1Space X] {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    IsClosed (insert x (range u)) := by
  refine IsSeqClosed.isClosed fun v z hv hvz ↦ ?_
  by_contra hz
  have hvx : Tendsto v atTop (𝓝 x) := by
    intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hu hU)
    have hF : (insert x (u '' Iio N)).Finite := ((finite_Iio N).image u).insert x
    have : ∀ᶠ n in atTop, v n ∉ insert x (u '' Iio N) :=
      hvz (hF.isClosed.isOpen_compl.mem_nhds fun h ↦
        hz (insert_subset_insert (image_subset_range _ _) h))
    refine this.mono fun n hn ↦ ?_
    obtain h | ⟨m, hm⟩ := hv n
    · exact absurd (Or.inl h) hn
    · have : N ≤ m := not_lt.1 fun hmN ↦ hn (Or.inr ⟨m, hmN, hm⟩)
      rw [← hm]
      exact hN m this
  exact hz (Or.inl (USSpace.eq_of_tendsto v z x hvz hvx))
/-- Sequential ∧ US ⇒ Strongly KC -/
@[pibase topology T000235]
theorem stronglyKCSpace_of_sequentialSpace_of_usSpace (X : Type*) [TopologicalSpace X]
    [SequentialSpace X] [USSpace X] :
    StronglyKCSpace X := by
  have : T1Space X := t1Space_iff_specializes_imp_eq.2 fun x y h ↦
    USSpace.eq_of_tendsto (fun _ ↦ x) x y tendsto_const_nhds (tendsto_const_nhds.mono_right h)
  refine ⟨fun K hK ↦ IsSeqClosed.isClosed fun u x hu hux ↦ ?_⟩
  by_contra hx
  obtain ⟨y, hyK, hy⟩ := hK (f := map u atTop)
    (le_principal_iff.2 (Eventually.of_forall (f := atTop) hu))
  have hyx : y ≠ x := fun h ↦ hx (h ▸ hyK)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hux (isOpen_compl_singleton.mem_nhds hyx.symm))
  have hS := isClosed_insert_range ((tendsto_add_atTop_iff_nat N).2 hux)
  have hyS : y ∉ insert x (range fun n ↦ u (n + N)) := by
    rintro (h | ⟨n, hn⟩)
    · exact hyx h
    · exact hN (n + N) (Nat.le_add_left _ _) hn
  obtain ⟨n, hn, hnN⟩ :=
    ((frequently_map.1 (hy.frequently (hS.isOpen_compl.mem_nhds hyS))).and_eventually
      (eventually_ge_atTop N)).exists
  exact hn (Or.inr ⟨n - N, by simp [Nat.sub_add_cancel hnN]⟩)

end PiBase
