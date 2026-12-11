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
* "Has a cofinite topology" (P000222) has no Mathlib counterpart; see
  `PiBase/Properties/HasCofiniteTopology.lean`.
* π-Base's "path connected" (P000037) also holds for the empty space,
  while Mathlib's `PathConnectedSpace` requires nonemptiness, so it is not linked.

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
