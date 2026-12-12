module

public import Mathlib

/-!
# Order-connected sets in connected linearly ordered spaces
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- In a preconnected linearly ordered space with the order topology, every order-connected
set is preconnected. -/
theorem isPreconnected_of_ordConnected {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [PreconnectedSpace X] {s : Set X} (hs : s.OrdConnected) :
    IsPreconnected s := by
  have key : ∀ (u v : Set X), IsOpen u → IsOpen v → s ⊆ u ∪ v → ∀ x ∈ s ∩ u, ∀ y ∈ s ∩ v,
      x < y → (s ∩ (u ∩ v)).Nonempty := by
    intro u v hu hv hsuv x hx y hy hxy
    have hA : IsOpen ((u ∪ Iio x) ∩ Iio y) := (hu.union isOpen_Iio).inter isOpen_Iio
    have hB : IsOpen ((v ∩ Ioi x) ∪ Ioi y) := (hv.inter isOpen_Ioi).union isOpen_Ioi
    have hcov : (univ : Set X) ⊆ (u ∪ Iio x) ∩ Iio y ∪ ((v ∩ Ioi x) ∪ Ioi y) := by
      intro z _
      rcases lt_trichotomy z x with h | h | h
      · exact .inl ⟨.inr h, h.trans hxy⟩
      · subst h; exact .inl ⟨.inl hx.2, hxy⟩
      · rcases lt_trichotomy z y with h' | h' | h'
        · rcases hsuv (hs.out hx.1 hy.1 ⟨h.le, h'.le⟩) with hz | hz
          · exact .inl ⟨.inl hz, h'⟩
          · exact .inr (.inl ⟨hz, h⟩)
        · subst h'; exact .inr (.inl ⟨hy.2, h⟩)
        · exact .inr (.inr h')
    obtain ⟨z, -, hzA, hzB⟩ := PreconnectedSpace.isPreconnected_univ _ _ hA hB hcov
      ⟨x, mem_univ _, ⟨.inl hx.2, hxy⟩⟩ ⟨y, mem_univ _, .inl ⟨hy.2, hxy⟩⟩
    rcases hzB with ⟨hzv, hzx⟩ | hzy
    · rcases hzA with ⟨hzu | hzx', hzy⟩
      · exact ⟨z, hs.out hx.1 hy.1 ⟨hzx.le, hzy.le⟩, hzu, hzv⟩
      · exact absurd hzx (not_lt.2 hzx'.le)
    · exact absurd hzy (not_lt.2 hzA.2.le)
  intro u v hu hv hsuv ⟨x, hx⟩ ⟨y, hy⟩
  rcases lt_trichotomy x y with h | rfl | h
  · exact key u v hu hv hsuv x hx y hy h
  · exact ⟨x, hx.1, hx.2, hy.2⟩
  · obtain ⟨z, hz⟩ := key v u hv hu (by rwa [union_comm]) y hy x hx h
    exact ⟨z, hz.1, hz.2.2, hz.2.1⟩

end PiBase
