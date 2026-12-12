module

public import Mathlib
public import PiBase.Properties.HasGroupTopology

/-!
# T000348: Has a group topology ∧ First countable ⇒ Pseudometrizable
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace PiBase

/-- Has a group topology ∧ First countable ⇒ Pseudometrizable -/
@[pibase topology T000348]
theorem pseudoMetrizableSpace_of_hasGroupTopology_of_firstCountableTopology (X : Type*)
    [TopologicalSpace X] [HasGroupTopology X] [FirstCountableTopology X] :
    TopologicalSpace.PseudoMetrizableSpace X := by
  obtain ⟨_, _⟩ := HasGroupTopology.exists_group (X := X)
  let := IsTopologicalGroup.rightUniformSpace X
  have : (uniformity X).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one']; infer_instance
  exact UniformSpace.pseudoMetrizableSpace

end PiBase
