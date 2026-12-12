module

public import Mathlib
public import PiBase.Properties.HasGDeltaPoints
public import PiBase.Properties.RadialSpace

/-!
# T000614: Radial ∧ Has points $G_\delta$ ⇒ Fréchet Urysohn
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Radial ∧ Has points $G_\delta$ ⇒ Fréchet Urysohn -/
@[pibase topology T000614]
theorem frechetUrysohnSpace_of_radialSpace_of_hasGDeltaPoints (X : Type*) [TopologicalSpace X]
    [RadialSpace X] [HasGDeltaPoints X] :
    FrechetUrysohnSpace X := by
  refine ⟨fun A p hp => ?_⟩
  obtain ⟨ι, _, _, _, _, s, hsA, hs⟩ := RadialSpace.exists_seq A p hp
  obtain ⟨T, hTo, hTc, hT⟩ := HasGDeltaPoints.isGδ_singleton (X := X) p
  obtain ⟨V, hV⟩ := (hTc.insert univ).exists_eq_range (insert_nonempty _ _)
  have hVo : ∀ n, IsOpen (V n) := by
    intro n
    have : V n ∈ insert (univ : Set X) T := by rw [hV]; exact mem_range_self n
    rcases this with h | h
    · rw [h]; exact isOpen_univ
    · exact hTo _ h
  have hVp : ∀ n, p ∈ V n := by
    intro n
    have : V n ∈ insert (univ : Set X) T := by rw [hV]; exact mem_range_self n
    rcases this with h | h
    · rw [h]; trivial
    · have : p ∈ ⋂₀ T := by rw [← hT]; rfl
      exact this _ h
  have hVi : ⋂ n, V n = {p} := by
    rw [hT, ← sInter_range, ← hV, sInter_insert, univ_inter]
  have hev : ∀ n, ∃ i, ∀ b, i ≤ b → s b ∈ V n := fun n =>
    eventually_atTop.1 (hs.eventually ((hVo n).mem_nhds (hVp n)))
  choose i hi using hev
  let j : ℕ → ι := fun n => Nat.rec (i 0) (fun k jk => max jk (i (k + 1))) n
  have hj_succ : ∀ n, j (n + 1) = max (j n) (i (n + 1)) := fun n => rfl
  have hjmono : Monotone j := monotone_nat_of_le_succ fun n => by
    rw [hj_succ]; exact le_max_left _ _
  have hij : ∀ n, i n ≤ j n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => rw [hj_succ]; exact le_max_right _ _
  rcases Classical.em (∃ m : ι, ∀ n, j n ≤ m) with hb | hb
  · obtain ⟨m, hm⟩ := hb
    have : s m ∈ ⋂ n, V n := mem_iInter.2 fun n => hi n m ((hij n).trans (hm n))
    rw [hVi, mem_singleton_iff] at this
    refine ⟨fun _ => p, fun _ => ?_, tendsto_const_nhds⟩
    rw [← this]; exact hsA m
  · push Not at hb
    refine ⟨fun n => s (j n), fun n => hsA _, ?_⟩
    intro W hW
    obtain ⟨a, ha⟩ := eventually_atTop.1 (hs.eventually hW)
    obtain ⟨n, hn⟩ := hb a
    refine mem_map.2 (eventually_atTop.2 ⟨n, fun m hm => ha _ ?_⟩)
    exact hn.le.trans (hjmono hm)

end PiBase
