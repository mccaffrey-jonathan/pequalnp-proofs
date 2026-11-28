# Build record for the consolidated package

Built on 2026-11-27 in a scratch clone of upstream at `02ec9b526`, at low priority (`nice -n 10`); the clone was restored afterwards.

## Versions

- Lean `leanprover/lean4:v4.36.0` (`lean --version`: 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9). Lake 5.0.0-src+611c117.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lean/lakefile.toml` and `lean/lake-manifest.json`.
- Build clone base: upstream `02ec9b52651032fd68e45f359f68603f4df8d843` (L-meta-17625, #38070, 2026-11-27 07:14 +0200).

## Which bases this build covers

I computed the transitive `PEqualNP` import closure of the nine package files (104 modules) from git blobs at three commits:

- fork main `016203d2b0b5eb93235fbbebf2848fcd0ec6491e`, the base of every fork branch;
- the build clone's `02ec9b526`;
- upstream main as fetched, FETCH_HEAD `011c1055a629f6ff65b2fd9373b17b85ac7fb496` (L-meta-26442, #39781, 18:49 +0200).

Every module in the closure has the same blob at all three commits, with one exception: `PEqualNP.Outside.L_meta_19456`, which fork main does not have. `lakefile.toml`, `lean-toolchain` and `lake-manifest.json` are also identical at all three. So this build stands for the package on `02ec9b526` and on `011c1055a`. It also stands for fork main `016203d2b`, provided `L_meta_19456` is present.

**`L_meta_19456`.** Upstream main has had `lean/PEqualNP/Outside/L_meta_19456.lean` since `ac890dbb336f295697bcd777ccb1e750b5617e63` (#32671, 2026-11-26 22:56 +0200). Its blob `c86da0fee773817e4fd8cc316f4132bb9c1b9ba9` is byte-identical to the copy on `halfgraph-exact`. Fork main lacks it, so this branch adds that verbatim copy; `HalfGraph.lean` imports it by its upstream name.

## Build commands

Run from the clone's `lean/` directory, with the files at their repo paths:

```
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.SharedLower
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.PlaneLower
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.BridgeSharp
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.PostedInstances
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.P6Rows
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.SpecialRow
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.CrownComposed
nice -n 10 lake build PEqualNP.MetaComplexity.Helpers.HalfGraph
nice -n 10 lake build PEqualNP.ProofComplexity.Helpers.ResTwoPHP43
# lake reported the three helpers up to date (built this morning from byte-identical sources),
# so they were also re-elaborated from source without writing any output:
nice -n 10 lake env lean PEqualNP/MetaComplexity/Helpers/SharedLower.lean
nice -n 10 lake env lean PEqualNP/MetaComplexity/Helpers/PlaneLower.lean
nice -n 10 lake env lean PEqualNP/MetaComplexity/Helpers/BridgeSharp.lean
# axioms: one file outside the repo that imports all nine modules
nice -n 10 lake env lean <scratch>/Axioms.lean
```

## Per-module result

| Module | Result | Time | Messages from the package file |
|---|---|---|---|
| `…Helpers.SharedLower` | `lake build` OK (up to date); fresh `lake env lean` rc 0 | 47 s fresh | none |
| `…Helpers.PlaneLower` | `lake build` OK (up to date); fresh rc 0 | 12 s fresh | none |
| `…Helpers.BridgeSharp` | `lake build` OK (up to date, replayed merged L-meta-9020); fresh rc 0 | 21 s fresh | none |
| `…Helpers.PostedInstances` | Built OK (it also built the dependency `Helpers.RepPath`) | 10 s | none |
| `…Helpers.P6Rows` | Built OK | 10 s | none |
| `…Helpers.SpecialRow` | Built OK | 22 s | linter only: 2 unused variables, 4 unused simp arguments, 1 deprecation (`ite_cond_eq_false`), unused-tactic notes at lines 367 and 411 |
| `…Helpers.CrownComposed` | Built OK | 17 s | none |
| `…Helpers.HalfGraph` | Built OK | 18 s | linter only: 3 deprecations (`if_neg`, `if_pos`), 2 unused simp arguments |
| `…ProofComplexity.Helpers.ResTwoPHP43` | Built OK | 17 s | none |

The only other messages are upstream warnings in `PEqualNP.Defs.*` and `RepReads` (Mathlib module-system imports, and `if_neg` deprecated), which appear on every build. The first two builds of `PostedInstances` failed: `unfold` and `omega` did not apply to the three direct `RepPath.path` calls. I rewrote those three proofs to state the forced count with an explicit type, and the third build passed. The package contains that final file.

**Source scan.** The package has no `sorry`, `admit`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern` or `unsafe`. Proofs by computation use `decide` and `decide +kernel`.

## `#print axioms`

`Axioms.lean` runs `#print axioms` on all 233 theorems the nine files declare at top level:

| File | Theorems |
|---|---|
| BridgeSharp | 59 |
| PlaneLower | 4 |
| SharedLower | 53 |
| CrownComposed | 20 |
| HalfGraph | 16 |
| SpecialRow | 34 |
| P6Rows | 12 |
| PostedInstances | 28 |
| ResTwoPHP43 | 7 |

It exited with rc 0. Every axiom used is in {`propext`, `Classical.choice`, `Quot.sound`}. The counts:

| Axioms | Theorems |
|---|---|
| all three | 165 |
| `propext` only | 38 |
| `propext`, `Quot.sound` | 27 |
| none | 3 |

A second check in the same file walks every theorem constant whose module is one of the nine, auxiliary ones included, and calls `Lean.collectAxioms` on each:

```
SWEEP theorem constants in package modules: 974; axioms used (union): [Quot.sound, Classical.choice, propext]; theorems with other axioms: []
```

The full `#print axioms` output follows, one theorem per line, in file order.

```
PEqualNP.MetaComplexity.BridgeSharp.wiresFrom_nil: [propext]
PEqualNP.MetaComplexity.BridgeSharp.wiresFrom_cons: [propext]
PEqualNP.MetaComplexity.BridgeSharp.getD_wiresFrom_of_lt: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.any_congr_of: [propext]
PEqualNP.MetaComplexity.BridgeSharp.any_range_map: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.getD_of_map_eq: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_orChain: [propext]
PEqualNP.MetaComplexity.BridgeSharp.chainOut_lt: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orChain_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orSet_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orSetOut_lt: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_orSet: [propext]
PEqualNP.MetaComplexity.BridgeSharp.length_orOuts: [propext]
PEqualNP.MetaComplexity.BridgeSharp.length_orSets: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orSets_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.litSets_mem: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_litSets: [propext]
PEqualNP.MetaComplexity.BridgeSharp.sum_range_const: [propext]
PEqualNP.MetaComplexity.BridgeSharp.length_orSets_litSets: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_lits: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.any_onehot: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.lits_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.any_range_val: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.grid_lt: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.grid_eq_iff: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_side: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.side_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.getD_ofFn: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.relabel_spec: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orGates_append: [propext]
PEqualNP.MetaComplexity.BridgeSharp.orGates_orChain: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orGates_orSet: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orGates_orSets: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orGates_lits: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.orGates_side: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.oneEach_getD: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.tableIndex_succ': [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.tableIndex_lt': [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.testBit_tableIndex': [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.tableIndex_testBit: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.adjFun_bits: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.length_side_half: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.bridgeCircuit_represents: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.bridge_lit: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.bridge_2s: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.repSizeAtMost_mono: [propext]
PEqualNP.MetaComplexity.BridgeSharp.circuit_lower_of_rep_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.sideCost_le: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.matching4_circuit: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.matching4_rep: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.crown4_lit: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.crown4_rep: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.relabel_spec_gen: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.rep_restrict: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.pad_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.succ_le_two_pow: [propext, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.add_two_le_two_pow: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.two_pow_le_sideCost: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.BridgeSharp.bridge_needs_more_than_2N: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PlaneLower.plane_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PlaneLower.plane1629_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PlaneLower.fano_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PlaneLower.fano1629: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.gf_eval: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.gf_lv: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.ev_sb: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.sb_id: [propext]
PEqualNP.MetaComplexity.SharedLower.mem_sb: [propext]
PEqualNP.MetaComplexity.SharedLower.nodup_sb: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.ev_congr: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.ptl_getD: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.ptl_length: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.oneEach_ptl: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.rw3_0: []
PEqualNP.MetaComplexity.SharedLower.rw3_1: []
PEqualNP.MetaComplexity.SharedLower.rw3_2: []
PEqualNP.MetaComplexity.SharedLower.bits511: [propext]
PEqualNP.MetaComplexity.SharedLower.pr_bit: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.dR_mem: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.dC_mem: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.roPat_closed: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.roPat_noPath: [propext]
PEqualNP.MetaComplexity.SharedLower.ro_roPat: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.lp_roPat: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.tb: [propext]
PEqualNP.MetaComplexity.SharedLower.lp_bit: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.forced_sub: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.hh_gf: [propext]
PEqualNP.MetaComplexity.SharedLower.gf_shape: [propext]
PEqualNP.MetaComplexity.SharedLower.hh_sb: [propext]
PEqualNP.MetaComplexity.SharedLower.fill_hf: [propext]
PEqualNP.MetaComplexity.SharedLower.hh_fill: [propext]
PEqualNP.MetaComplexity.SharedLower.sb_fill: [propext]
PEqualNP.MetaComplexity.SharedLower.fill_sbx: [propext]
PEqualNP.MetaComplexity.SharedLower.fill_pk: [propext]
PEqualNP.MetaComplexity.SharedLower.fill_sbh: [propext]
PEqualNP.MetaComplexity.SharedLower.mem_fill: [propext]
PEqualNP.MetaComplexity.SharedLower.mem_sb_r: [propext]
PEqualNP.MetaComplexity.SharedLower.sub_sb: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.card_sb_le: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.card_fill_le: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.stepX: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.create: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.step: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.walk2: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.shared_form: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.pr_fill: [propext]
PEqualNP.MetaComplexity.SharedLower.cover: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.key_div: [propext, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.key_mod: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.depb_mem: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.shared_ind: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.mkS_prop: [propext]
PEqualNP.MetaComplexity.SharedLower.shared_P4: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.shared_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.SharedLower.p6_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.gate_mono: [propext, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.fold_mono: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.eval_mono: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.ofFn_get: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.ofFn_le: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.pairPt_count: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.th2_extend: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.fanInTwo_of_monotone2: [propext]
PEqualNP.MetaComplexity.CrownComposed.crown_to_th2: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown6_ge19: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown7_ge23: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown6_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown7_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown_lower_3n2: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown6_upper: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown7_upper: [propext, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.repSize_crown6: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.repSize_crown7: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.singlePt_count: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.CrownComposed.crown_iff_th2: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.col_count_succ: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.staircase_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.staircase_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_strict_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_strict_lower_sharp: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.s0: [propext]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.s1: [propext]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.s2: [propext]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.sfX: [propext]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.sfY: [propext, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.sfG: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.StrictUpper.sgate_ok: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_strict_upper: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.HalfGraph.halfgraph_strict_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.forcedL_card: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.forcedR_card: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.lower_of_p6: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.rep_mono: [propext]
PEqualNP.SpecialRow.lower19534: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.lower20543: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.lower20576: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.getD_snoc': [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.spec: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.vX: [propext]
PEqualNP.SpecialRow.vY: [propext, Quot.sound]
PEqualNP.SpecialRow.vA: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.vO: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.eqGate_ok: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.eq_upper: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.hX: [propext]
PEqualNP.SpecialRow.hY: [propext, Quot.sound]
PEqualNP.SpecialRow.hG: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.hC: [propext]
PEqualNP.SpecialRow.hT: [propext, Quot.sound]
PEqualNP.SpecialRow.hL: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.g43_ok: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.up20543: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.eq_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.eq_lower_reads: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_19534_plus: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_19534_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_20543_plus: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_20544_minus: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_20543_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_20576_plus: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.L_meta_20576_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.equality_exact: [propext, Classical.choice, Quot.sound]
PEqualNP.SpecialRow.equality_fanin_upper: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.r21036: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.r20532: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.r20407: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.r20989: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_21036_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_20532_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_20407_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.rep_lower_of_not: [propext, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_21036_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_20532_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.L_meta_20407_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.P6Rows.no_p6_20989: [propext]
PEqualNP.MetaComplexity.PostedInstances.p4_lower: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23314: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_21824: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_21021: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_9195: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_4x6_7387710: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23411: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_20470: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23091: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_20924: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23761_rows: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23761: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23070: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23069: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.forced_23329: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23314_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_21824_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_21021_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_9195_shared: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.rep_4x6_7387710_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23411_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_20470_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23091_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_20924_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23761_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23070_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23069_false: [propext, Classical.choice, Quot.sound]
PEqualNP.MetaComplexity.PostedInstances.L_meta_23329_false: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.memD: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.chkK_sound: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.axPHP_sound: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.hc: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.hm: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43.hl: [propext, Classical.choice, Quot.sound]
PEqualNP.ProofComplexity.ResTwoPHP43: [propext, Classical.choice, Quot.sound]
```

## Addendum, 28 Nov: ThresholdEight and ThresholdEightCor

Built on 2026-11-28 in `E:\pnp-collective\work\lean` at `579a57d4c` (L-meta-50045, #53978), with `ThresholdEight.lean`, `ThresholdEightCor.lean` and this branch's `CrownComposed.lean` copied to their repo paths. Same Lean (4.36.0), Mathlib pin, `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` as above (identical blobs). The transitive `PEqualNP` import closure of the two files has 95 modules. Apart from CrownComposed, which is not on main and was taken from this branch, every module has the same blob at `579a57d4c` and on this branch.

```
lake build PEqualNP.MetaComplexity.Helpers.ThresholdEight      # Built (23 s)
lake build PEqualNP.MetaComplexity.Helpers.ThresholdEightCor   # Built (13 s); also rebuilt CrownComposed (14 s)
```

| Module | Result | Time | Messages from the package file |
|---|---|---|---|
| `…Helpers.ThresholdEight` | Built OK | 23 s | linter only: unused variables |
| `…Helpers.ThresholdEightCor` | Built OK | 13 s | none |

`#print axioms` at the end of each file covers its main theorems: `circuitEightLower`, `crown8_ge27`, `crown8_lower`, `crown8_upper`, `repSize_crown8`, `crown_lower_3n3`, `m8_eq`, `m9_lower`, `m9_eq`, `crown9_upper` and `repSize_crown9`. Every one uses only `propext`, `Classical.choice` and `Quot.sound`. Neither file has `sorry`, `admit`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern` or `unsafe`.

## Addendum, 28 Nov (later): ThresholdTen

Built in `E:\pnp-collective\work\lean` at `579a57d4c`, as above, with ThresholdEight, ThresholdEightCor, CrownComposed and ThresholdTen at their repo paths. The import closure has 96 modules (the 95 above plus merged L-meta-18262, the same blob `0bf0afe` on this branch, at `579a57d4c` and on upstream main `f489e81`). Apart from CrownComposed, every blob is the same at `579a57d4c` and on this branch.

```
lake build PEqualNP.MetaComplexity.Helpers.ThresholdTen   # built L_meta_18262 (18 s) and ThresholdTen (133 s)
```

`#print axioms`: `circuitTenLower`, `crown10_ge34`, `crown10_lower`, `m10_eq` and `repSize_crown10` use `propext`, `Classical.choice` and `Quot.sound`; `crown10_upper` uses `propext` only. There is no `sorry`, `admit`, `native_decide`, `ofReduceBool`, `implemented_by`, `extern` or `unsafe`. Exact restatements of `circuitTenLower`, `crown10_ge34`, `repSize_crown10` and the upper half of `m10_eq` type-check outside the namespace.

## Addendum, 28 Nov (later still): ThresholdTenCor

Same setup as the ThresholdTen addendum. `lake build PEqualNP.MetaComplexity.Helpers.ThresholdTenCor`: built (13 s). `crown_lower_3n4` and `m_lower_2n4` use `propext`, `Classical.choice` and `Quot.sound`.

## sha256

The sha256 of every file in the package except this one, with paths relative to the repository root (INDEX.md is `notes/campaign/INDEX.md`). For each source-branch file, the git blob id (`git hash-object`) equals the blob on its branch. The files are UTF-8 with LF line endings.

| sha256 | git blob | path |
|---|---|---|
| `e65133c7ba72975c6a3336cb72e3bbdf040c72632ebf078da8fdbb06cf8c24a9` | `b56c1cef03498e1a78eb6ebdfcc1b66a45facca6` | `lean/PEqualNP/MetaComplexity/Helpers/BridgeSharp.lean` |
| `c48af411694aacd41d723c4f61cf5095d242fe0758ae81a5c99d8c000525e489` | `25bca0cb8ac3faadb1c08cff048481294bb99ecb` | `lean/PEqualNP/MetaComplexity/Helpers/CrownComposed.lean` |
| `35173fec97b70cc3f7f1f73d937d2158256c6ab70c409f0aec98e68d82e9165d` | `084998f5a491a4a0aba237b79d364e0e86f5186f` | `lean/PEqualNP/MetaComplexity/Helpers/HalfGraph.lean` |
| `ca6bb35f7c247820c4dcbef5165f7377e5cd1e63e6fa58e7cb6c5ba4c37705d2` | `4cd6ab68591a22a7fb6f8abd3b904bb9785062bb` | `lean/PEqualNP/MetaComplexity/Helpers/P6Rows.lean` |
| `6ed6e889d8830514f2fba9226128bafdc843491f027a3bd28dea7060276f3fe3` | `61d18a08ea3995840fff10c0cea3ce0b097e0dcd` | `lean/PEqualNP/MetaComplexity/Helpers/PlaneLower.lean` |
| `a65585b200813a4b72f906b7095b903d61e44ad4aff9f3b80edf974200c58b45` | `d31104c3cc7de6d3d9b7c14ee135fa9978801e5f` | `lean/PEqualNP/MetaComplexity/Helpers/PostedInstances.lean` |
| `587a796c1bc7099d1df8cf20c3355cf8ca9d7fb427c37760c683bd4234b51afa` | `658d1e6f653a3a6506badfddca9f8655ad431f5d` | `lean/PEqualNP/MetaComplexity/Helpers/SharedLower.lean` |
| `b8d93ad1e319fb04902890b69dad342cd6ab7a35c119491c256bf24c728a5f2e` | `0069c06c446d11e8f95596f7b3cc3086535a6775` | `lean/PEqualNP/MetaComplexity/Helpers/SpecialRow.lean` |
| `15aebf1653962727c85420c925afd5b238c665ba03f502a4347d16111944ca6f` | `c7ee8fc7a8710e0453cde8437202bca629ef0f31` | `lean/PEqualNP/ProofComplexity/Helpers/ResTwoPHP43.lean` |
| `3f8aa3f58fcda74795243ba971790130b34a31f1b536ccdfc5e786fbdb81c8c4` | `c86da0fee773817e4fd8cc316f4132bb9c1b9ba9` | `lean/PEqualNP/Outside/L_meta_19456.lean` |
| `52d2014bd7eb1c6c72b7fd2237b6fb6bb04b966a4f1395b4deac0bc75f3480e4` | `60be15c774886aa0e8d991da002725484c9f4d31` | `notes/campaign/INDEX.md` |
