module

public import Mathlib
public import PiBase.Properties.WeaklyFirstCountableSpace

/-!
# T000309: First countable ⇒ Weakly first countable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- First countable ⇒ Weakly first countable -/
@[pibase topology T000309]
theorem weaklyFirstCountableSpace_of_firstCountableTopology (X : Type*) [TopologicalSpace X]
    [FirstCountableTopology X] :
    WeaklyFirstCountableSpace X := by
  refine ⟨fun x ↦ (𝓝 x).exists_antitone_basis.choose, fun x ↦ ?_, fun U ↦ ?_⟩
  · have h := (𝓝 x).exists_antitone_basis.choose_spec
    exact ⟨h.antitone, fun n ↦ mem_of_mem_nhds (h.mem n)⟩
  · refine ⟨fun hU x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    · exact (𝓝 x).exists_antitone_basis.choose_spec.mem_iff.1 (hU.mem_nhds hx)
    · exact (𝓝 x).exists_antitone_basis.choose_spec.mem_iff.2 (h x hx)


end PiBase
