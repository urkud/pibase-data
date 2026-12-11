module

public import Mathlib
public import PiBase.Meta

/-!
# π-Base properties that already exist in Mathlib

π-Base properties are formalized as predicates `(X : Type*) → [TopologicalSpace X] → Prop`
(usually Mathlib classes). Each `pibase_link` line below has been checked against the
definition on the website. Some caveats:

* π-Base considers the empty space connected and hyperconnected,
  so these correspond to `PreconnectedSpace` and `PreirreducibleSpace`,
  not `ConnectedSpace`/`IrreducibleSpace`.
* "Empty" (P000137) is `IsEmpty`, and "has multiple points" (P000125) is `Nontrivial`.
* π-Base's "path connected" (P000037) and "simply connected" (P000200) hold for the empty
  space, while Mathlib's `PathConnectedSpace` and `SimplyConnectedSpace` require nonemptiness.
  These are defined in this repo as `PiBase.PrepathConnectedSpace` and
  `PiBase.PresimplyConnectedSpace`.
* "Locally contractible" (P000223) asks for a base of contractible open sets; Mathlib's
  `LocallyContractibleSpace` is π-Base's "$LC$" (P000225).

* "$k_2$-space" (P000141) quantifies over all compact Hausdorff spaces; π-Base does not care
  about universes, so we link `CompactlyGeneratedSpace`, which uses those in the universe of `X`.

Properties without a Mathlib counterpart are defined in the other files of
`PiBase/Properties/`.

These links should eventually move to Mathlib as `@[pibase topology Pxxxxxx]` attributes
(as was done for `BaireSpace`/P000064), see leanprover-community/mathlib4#47238.
Once that PR lands, delete this file and rerun `lake exe pibase export`.
-/

pibase_link P000001 T0Space
pibase_link P000002 T1Space
pibase_link P000003 T2Space
pibase_link P000004 T25Space
pibase_link P000005 T3Space
pibase_link P000006 T35Space
pibase_link P000007 T4Space
pibase_link P000008 T5Space
pibase_link P000011 RegularSpace
pibase_link P000012 CompletelyRegularSpace
pibase_link P000013 NormalSpace
pibase_link P000014 CompletelyNormalSpace
pibase_link P000015 PerfectlyNormalSpace
pibase_link P000016 CompactSpace
pibase_link P000017 SigmaCompactSpace
pibase_link P000018 LindelofSpace
pibase_link P000020 SeqCompactSpace
pibase_link P000026 TopologicalSpace.SeparableSpace
pibase_link P000027 SecondCountableTopology
pibase_link P000028 FirstCountableTopology
pibase_link P000030 ParacompactSpace
pibase_link P000036 PreconnectedSpace
pibase_link P000039 PreirreducibleSpace
pibase_link P000041 LocallyConnectedSpace
pibase_link P000047 TotallyDisconnectedSpace
pibase_link P000048 TotallySeparatedSpace
pibase_link P000049 ExtremallyDisconnected
pibase_link P000052 DiscreteTopology
pibase_link P000053 TopologicalSpace.MetrizableSpace
pibase_link P000057 Countable
pibase_link P000125 Nontrivial
pibase_link P000129 IndiscreteTopology
pibase_link P000137 IsEmpty

-- Tagged in mathlib4#47238 as well
pibase_link P000019 CountablyCompactSpace
pibase_link P000023 WeaklyLocallyCompactSpace
pibase_link P000042 LocallyPathConnectedSpace
pibase_link P000055 TopologicalSpace.IsCompletelyMetrizableSpace
pibase_link P000067 T6Space
pibase_link P000075 SpectralSpace
pibase_link P000078 Finite
pibase_link P000079 SequentialSpace
pibase_link P000080 FrechetUrysohnSpace
pibase_link P000090 AlexandrovDiscrete
pibase_link P000116 PolishSpace
pibase_link P000121 TopologicalSpace.PseudoMetrizableSpace
pibase_link P000130 LocallyCompactSpace
pibase_link P000131 HereditarilyLindelofSpace
pibase_link P000134 R1Space
pibase_link P000135 R0Space
pibase_link P000140 CompactlyCoherentSpace
pibase_link P000141 CompactlyGeneratedSpace
pibase_link P000192 QuasiSober
pibase_link P000199 ContractibleSpace
pibase_link P000208 TopologicalSpace.NoetherianSpace
pibase_link P000225 LocallyContractibleSpace
