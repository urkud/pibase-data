module

public import Mathlib
public import PiBase.Properties.PSpace

/-!
# T000225: First countable ∧ P-space ⇒ Alexandrov
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ∧ P-space ⇒ Alexandrov -/
@[pibase topology T000225]
theorem alexandrovDiscrete_of_firstCountableTopology_of_pSpace (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] [PSpace X] :
    AlexandrovDiscrete X := by
  refine ⟨fun S hS ↦ isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_⟩
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  refine ⟨⋂ n, interior (u n), fun y hy ↦ mem_sInter.2 fun s hs ↦ ?_,
    PSpace.isOpen_iInter _ fun n ↦ isOpen_interior,
    mem_iInter.2 fun n ↦ mem_interior_iff_mem_nhds.2 (hu.mem n)⟩
  obtain ⟨n, -, hn⟩ := hu.toHasBasis.mem_iff.1 ((hS s hs).mem_nhds (mem_sInter.1 hx s hs))
  exact hn (interior_subset (mem_iInter.1 hy n))


end PiBase
