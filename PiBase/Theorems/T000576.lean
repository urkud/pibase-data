module

public import Mathlib
public import PiBase.Properties.AlmostDiscreteSpace
public import PiBase.Properties.DoorSpace
public import PiBase.Properties.UltraconnectedSpace

/-!
# T000576: Door ∧ Ultraconnected ∧ Has multiple points ⇒ Almost discrete
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Door ∧ Ultraconnected ∧ Has multiple points ⇒ Almost discrete -/
@[pibase topology T000576]
theorem almostDiscreteSpace_of_doorSpace_of_ultraconnectedSpace_of_nontrivial (X : Type*)
    [TopologicalSpace X] [DoorSpace X] [UltraconnectedSpace X] [Nontrivial X] :
    AlmostDiscreteSpace X := by
  -- two distinct points cannot both have closed singletons
  have key : ∀ x y : X, x ≠ y → IsClosed {x} → IsClosed {y} → False := by
    intro x y hxy hx hy
    obtain ⟨z, hz⟩ := UltraconnectedSpace.inter_nonempty _ _ hx hy (singleton_nonempty x)
      (singleton_nonempty y)
    exact hxy (hz.1.symm.trans hz.2)
  have hne : ∃ p : X, ¬IsOpen {p} := by
    by_contra hall
    push Not at hall
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have hdisc : DiscreteTopology X := discreteTopology_iff_isOpen_singleton.2 hall
    exact key a b hab (isClosed_discrete _) (isClosed_discrete _)
  obtain ⟨p, hp⟩ := hne
  have hpc : IsClosed {p} := (DoorSpace.isOpen_or_isClosed {p}).resolve_left hp
  refine ⟨⟨p, hp, fun x hx ↦ ?_⟩⟩
  exact (DoorSpace.isOpen_or_isClosed {x}).resolve_right fun h ↦ key x p hx h hpc

end PiBase
