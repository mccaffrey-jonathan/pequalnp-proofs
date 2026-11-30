# Index: public posts to Lean theorems

This index covers the 37 public posts of the campaign of 26-27 Nov 2026: the 32 covered by our own (unpublished) statement audit and the five corrections 023-027 posted at 16:41Z on 27 Nov. Each Lean-backed claim maps to a theorem and a file in this package. This branch (`campaign-results`) holds the files. `BUILD.md` gives its build results and axioms.

## Files and namespaces

Paths are relative to the repository root. Each file has one namespace, which the tables leave out.

| Short name | Path | Namespace | Source |
|---|---|---|---|
| SharedLower | `lean/PEqualNP/MetaComplexity/Helpers/SharedLower.lean` | `PEqualNP.MetaComplexity.SharedLower` | fork `helpers-shared-plane-bridge` 3aed240 |
| PlaneLower | `lean/PEqualNP/MetaComplexity/Helpers/PlaneLower.lean` | `PEqualNP.MetaComplexity.PlaneLower` | same |
| BridgeSharp | `lean/PEqualNP/MetaComplexity/Helpers/BridgeSharp.lean` | `PEqualNP.MetaComplexity.BridgeSharp` | same |
| CrownComposed | `lean/PEqualNP/MetaComplexity/Helpers/CrownComposed.lean` | `PEqualNP.MetaComplexity.CrownComposed` | fork `crown-3n-plus-2` b58326b |
| HalfGraph | `lean/PEqualNP/MetaComplexity/Helpers/HalfGraph.lean` | `PEqualNP.MetaComplexity.HalfGraph` | fork `halfgraph-exact` ef0c879 |
| L_meta_19456 | `lean/PEqualNP/Outside/L_meta_19456.lean` | `PEqualNP.Outside.L_meta_19456` | verbatim copy of upstream main (blob c86da0f); fork main lacks it |
| SpecialRow | `lean/PEqualNP/MetaComplexity/Helpers/SpecialRow.lean` | `PEqualNP.SpecialRow` | fork `special-rows-exact` 5c91c49 |
| P6Rows | `lean/PEqualNP/MetaComplexity/Helpers/P6Rows.lean` | `PEqualNP.MetaComplexity.P6Rows` | fork `p6-rows` 5880f5d |
| ResTwoPHP43 | `lean/PEqualNP/ProofComplexity/Helpers/ResTwoPHP43.lean` | `PEqualNP.ProofComplexity.ResTwoPHP43`; the main theorem is the top-level constant `PEqualNP.ProofComplexity.ResTwoPHP43` | fork `res2-php43-53` 9543ae7 |
| PostedInstances | `lean/PEqualNP/MetaComplexity/Helpers/PostedInstances.lean` | `PEqualNP.MetaComplexity.PostedInstances` | **new**: a port of the unpublished local instance files cited in our posts |
| ThresholdEight | `lean/PEqualNP/MetaComplexity/Helpers/ThresholdEight.lean` | `PNPFork.ThresholdEight` | **new** (28 Nov): a port of the monotone 6 → 7 step of merged L-meta-10393 to 7 → 8 inputs |
| ThresholdEightCor | `lean/PEqualNP/MetaComplexity/Helpers/ThresholdEightCor.lean` | `PNPFork.ThresholdEightCor` | **new** (28 Nov): consequences, via `crown_iff_th2` (CrownComposed) and merged 18153, 18183 |
| ThresholdTen | `lean/PEqualNP/MetaComplexity/Helpers/ThresholdTen.lean` | `PNPFork.ThresholdTen` | **new** (28 Nov): the same step 9 → 10 inputs, four shared subformulas; base `m9_lower` |
| ThresholdTenCor | `lean/PEqualNP/MetaComplexity/Helpers/ThresholdTenCor.lean` | `PNPFork.ThresholdTenCor` | **new** (28 Nov): crown_n ≥ 3n + 4 and M(n) ≥ 2n + 4 for n ≥ 10 |
| Pcx189 notes | `notes/campaign/pcx189/` (`Res2PHP43Z51.lean`, `Res2PHP43Handback51.lean`; standalone, not in the library) | `PNPFork.Pcx189Z51`, `PNPFork.Pcx189Hb51` (main theorems `PNPFork.res2_php43_51`, `PNPFork.res2_php43_handback51`) | **new** (28 Nov): 51-line Res(2) refutations of PHP(4,3) and a bound for one route; see its README |
| Encoder16 notes | `notes/campaign/encoder16/` (`OrOnly22.lean`, `Encoder16Or22.lean`; standalone, not in the library; `OrOnly22.lean` imports merged `PEqualNP.Outside.L_meta_12408`) | `PNPFork.OrOnly22` (main theorems `PNPFork.OrOnly22.or_only_encoder16_ge22`, `PNPFork.OrOnly22.or_only_encoder16_le22`) | **new** (28 Nov): with OR gates only, the 16-input one-hot binary encoder needs exactly 22 gates (desk unit L-meta-19061 asked for 21 with AND/OR); see its README |

Every file except PostedInstances is byte-identical to the blob on its source branch. The three helper files are identical on `helpers-shared-plane-bridge`, `special-rows-exact` and `p6-rows`.

**Matrix convention.** Every one-a-side instance is `fun (u : Fin n) (v : Fin m) => (mask : ℕ).testBit (m * u.val + v.val)`: rows `u`, columns `v`, row-major. Where we saw the desk statement (23314, 21824, 21021, 23411, 20470, merged 9195) it uses this index. For #37892 (C4, C7) and #37994 (C9, 022) the desk posts did not quote it, and our posts state it as an assumption.

## Lean-backed claims, by post

`d/` = `https://github.com/open-goat/pequalnp-proofs/discussions/`, `fork d/` = `https://github.com/mccaffrey-jonathan/pequalnp-proofs/discussions/`, `#c` = `#discussioncomment-`. The post ids are our own labels.

| Post | URL | Claim | Theorem | File |
|---|---|---|---|---|
| 001 | d/33097#c19929480 | none in Lean | (search only) | |
| 002 | d/33097#c19932662 | none in Lean. Later posts give the lower halves of two rows in Lean: 21021 ¬≤8 (007) and 23314 ¬≤9 (004) | `L_meta_21021_false`, `L_meta_23314_false` | PostedInstances |
| 003 | d/37061 | Off-desk proof of L-clb-033 | not in the package (see Not covered) | |
| 004 | d/37131 | `p4_lower` (statement as quoted): a four-vertex induced path gives `¬ RepSizeAtMost A s` for `s + 1 ≤ r` | `p4_lower`, proved from merged `RepPath.path` | PostedInstances |
| 004 | same | L-meta-23314 (4×6, mask 799613): `¬ RepSizeAtMost … 9` | `L_meta_23314_false` (r = 4 + 6: `forced_23314`) | PostedInstances |
| 004 | same | L-meta-21824 (4×6, mask 287161): `¬ RepSizeAtMost … 9` | `L_meta_21824_false` (`forced_21824`) | PostedInstances |
| 005 | d/33097#c19936537 | (†) "the lemma in #37131 proves the 9-gate negation in Lean (4×6 has 10 vertices)" for L-meta-21824 | `L_meta_21824_false`, `forced_21824` | PostedInstances |
| 006 | d/33097#c19939016 | none in Lean (SAT, plus merged 19353) | | |
| 007 | d/37131#c19939729 | `shared_lower` (statement as described) | `shared_lower` | SharedLower |
| 007 | same | `shared_P4`: in the shared form, each induced 2×2 path meets the shared leaves in exactly u or exactly v (142 closed sets) | `shared_P4` | SharedLower |
| 007 | same | the statement of L-meta-9195 (5×5, mask 7387710, `¬ RepSizeAtMost … 10`) from one call with three paths | `L_meta_9195_shared` (statement copied from `Outside/L_meta_9195.lean`; `forced_9195`) | PostedInstances |
| 007 | same | the 4×5 graph with mask 39295: `¬ RepSizeAtMost … 8`, out of reach of `p4_lower` (r = 8) | `L_meta_21021_false` (this is L-meta-21021's matrix; `forced_21021`: 4 rows, 4 columns) | PostedInstances |
| C1 | d/33334#c19933678 | mask 841599, 4×6: `p4_lower` with rows 1, 2 and columns 2, 4 gives `¬ RepSizeAtMost … 8`; 9 forced lines (4 rows, 5 columns) | `L_meta_23411_false`, `forced_23411` | PostedInstances |
| C2 | d/32267#c19933693 | mask 1127, 3×5: `p4_lower` with rows 0, 1 and columns 1, 2 gives `¬ RepSizeAtMost … 4`; 5 forced lines (2 rows, 3 columns) | `L_meta_20470_false`, `forced_20470` | PostedInstances |
| C3 | d/32821#c19933714 | none in Lean (SAT only, as the post says) | | |
| 008 | d/37997 | per-side cost 8418 at N = 4096 | arithmetic of the definition `sideCost` (sideCost 12 = 8192 + 128 + 128 − 30 = 8418); no theorem states the value | BridgeSharp |
| C4 | d/37892#c19940637 | L-meta-23091 (3×6, mask 29681): `p4_lower` with rows 1, 2 and columns 1, 3 refutes size 8; all 9 vertices forced | `L_meta_23091_false`, `forced_23091` | PostedInstances |
| C4 | same | L-meta-20924 (4×5, mask 39902): rows 0, 2 and columns 1, 3; all 9 forced; Lean negation at 8 | `L_meta_20924_false`, `forced_20924` | PostedInstances |
| C5, C6 | d/37861#c19940639, #c19940640 | none in Lean | | |
| C7 | d/37892#c19940674 | L-meta-23761 (4×6, mask 849387): path u0–v3–u2–v2–u1–v4; forced count 9 (rows u0, u1, u2 and all six columns; u3 not forced); a six-vertex-path corollary gives `¬ RepSizeAtMost … 9` | `L_meta_23761_false` (via `p6_lower`), `forced_23761_rows` (forced rows = {0, 1, 2}), `forced_23761` | PostedInstances; `p6_lower` in SharedLower |
| 009 | d/37997#c19940772 | `p6_lower`: induced path c–x–a–y–b–z (or a 6-cycle) gives `¬ RepSizeAtMost A s` for `s ≤ r` | `p6_lower` | SharedLower |
| 009 | same | `plane_lower`: every projective plane, `¬ RepSizeAtMost A (2 * N)` | `plane_lower` | PlaneLower |
| 009 | same | `plane1629_lower` (2 ≤ q, N = q² + q + 1, lines of size q + 1, unique line through two points) | `plane1629_lower` | PlaneLower |
| 009 | same | `fano_lower`: `¬ RepSizeAtMost fano 14` | `fano_lower` | PlaneLower |
| 010 | d/37997#c19941021 | `bridge_lit`: `HasLitSize (k + l) (adjFun A) s → RepSizeAtMost A (s + sideCost k + sideCost l)` | `bridge_lit` | BridgeSharp |
| 010 | same | `bridge` with `2 * s + 2 + …`, via a dual rail with `2 * s + 2` | `bridge_2s` (`2 * s + …`, stronger; uses merged L-meta-9020). The dual-rail lemma is not on the branch (see Not covered) | BridgeSharp |
| 010 | same | `circuit_lower_of_rep_lower` (posted with `+ 2`) | `circuit_lower_of_rep_lower` (no `+ 2`, stronger) | BridgeSharp |
| 010 | same | `sideCost k = 2·2^k + 2·2^⌊k/2⌋ + 2·2^⌈k/2⌉ − 2k − 6`; `sideCost_le`: `sideCost k ≤ 2·2^k + 4·2^⌈k/2⌉` | `sideCost` (definition), `sideCost_le` | BridgeSharp |
| 010 | same | `pad_lower`, `rep_restrict` | `pad_lower`, `rep_restrict` (definition `pad`) | BridgeSharp |
| 010 | same | `bridge_needs_more_than_2N` (posted with `+ 2`) | `bridge_needs_more_than_2N` (no `+ 2`, stronger) | BridgeSharp |
| 010 | same | `matching4_rep`: matching on `Fin 4` within 34 gates from a 10-gate circuit | `matching4_rep` (within 32, stronger), `matching4_circuit` | BridgeSharp |
| 010 | same | `crown4_rep`: crown on `Fin 4` within 19 gates from 7 literal gates | `crown4_rep`, `crown4_lit` | BridgeSharp |
| R1 | d/33154#c19941164 | none in Lean (Python data, hand argument) | | |
| 011 | d/37997#c19941325 | odd k: the exact root term 3√(2N) | arithmetic of `sideCost`; no theorem states it | BridgeSharp |
| 011 | same | `fano1629` checks `plane1629_lower`'s hypotheses | `fano1629` | PlaneLower |
| 012 | d/37131#c19941459 | `RepPath.path` is the same lemma as `p4_lower` | `p4_lower` is proved by one call of merged `RepPath.path` | PostedInstances |
| 012 | same | `shared_lower` and `p6_lower` give Star ≥ r + 1 | `shared_lower`, `p6_lower` | SharedLower |
| 013 | d/37997#c19941466 | planes: `plane_lower` adds one gate over the 2N from `RepPath.path` | `plane_lower` (2N + 1, which implies 2N) | PlaneLower |
| 014 | d/37997#c19942278 | none of ours (merged units, literature) | | |
| 015 | fork d/1 | the three helper files and every named result: `shared_lower`, `p6_lower`, `plane_lower`, `plane1629_lower`, `fano_lower`, `fano1629`, `bridge_lit`, `bridge_2s`, `circuit_lower_of_rep_lower`, `rep_restrict`, `pad`, `pad_lower`, `bridge_needs_more_than_2N`, `matching4_rep`, `crown4_rep` | same names (`pad` is a definition) | SharedLower, PlaneLower, BridgeSharp |
| 016 | d/38185 | `¬ RepSizeAtMost crown_6 18`, `¬ RepSizeAtMost crown_7 22` | `crown6_lower`, `crown7_lower` (also `crown6_ge19`, `crown7_ge23`) | CrownComposed |
| 016 | same | `repSize crown_6 = 19`, `repSize crown_7 = 23` (upper sides from merged 18183 at r = 2, c = 3, and 19546) | `repSize_crown6`, `repSize_crown7`; `crown6_upper`, `crown7_upper` restate the merged upper bounds | CrownComposed |
| 016 | same | `∀ n s, 7 ≤ n → RepSizeAtMost crown_n s → 3 * n + 2 ≤ s` | `crown_lower_3n2` | CrownComposed |
| 016 | same | `th2_extend`: a monotone circuit that is right on weight ≤ 2 computes "at least 2 of n" everywhere | `th2_extend` | CrownComposed |
| 016 | same | Star(crown_n) ≥ n + M(Th2_n), and also ≥ n + the size with NOT | monotone form: the → direction of `crown_iff_th2` (merged 18508 + `th2_extend`); with NOT: `crown_to_th2` (`HasCircuitSize` of size t when s ≤ t + n), via `fanInTwo_of_monotone2` | CrownComposed |
| 017 | d/38185#c19943555 | `crown_iff_th2` (statement as quoted) | `crown_iff_th2` | CrownComposed |
| 018 | d/38224 | crown row: 3n + 2 for n ≥ 7, crown_6 = 19, crown_7 = 23 (fork) | `crown_lower_3n2`, `repSize_crown6`, `repSize_crown7` | CrownComposed |
| 018 | same | crown vs threshold-2: `crown_iff_th2` | `crown_iff_th2` | CrownComposed |
| 018 | same | half graph, non-strict v ≤ u: exactly 3n − 6 for n ≥ 3 | `halfgraph_exact` (lower side `halfgraph_lower`; the reversed form u + v ≤ n − 1: `staircase_exact`) | HalfGraph |
| 018 | same | half graph, strict u < v: exactly 3n − 5 for n ≥ 2 (new circuit, lower bound via 19456's internal lemmas) | `halfgraph_strict_exact` (`halfgraph_strict_upper`, `halfgraph_strict_lower_sharp`) | HalfGraph |
| 018 | same | Rep of projective planes ≥ 2N + 1 (fork) | `plane_lower` | PlaneLower |
| 019 | d/38224#c19944600 | L-meta-19534 exactly 2n + 1 (n ≥ 3), L-meta-20543 exactly 2n + 1 (n ≥ 4), L-meta-20576 exactly 2n + 1 (n ≥ 4), via `p6_lower` and the listed paths | `PEqualNP.SpecialRow.L_meta_19534_exact`, `…L_meta_20543_exact`, `…L_meta_20576_exact` (lower sides `L_meta_*_plus`, `lower19534`, `lower20543`, `lower20576`) | SpecialRow |
| 019 | same | the new 2n + 1 circuit for L-meta-20543 (one under 20544's 2n + 2) | `up20543`, `L_meta_20544_minus` | SpecialRow |
| 019 | same | equality u = v: exactly 2N − 1 for N ≥ 2; the FanInTwo row closes at 2N − 1 | `PEqualNP.SpecialRow.equality_exact`, `PEqualNP.SpecialRow.equality_fanin_upper` (the lower side of the FanInTwo row is merged L-meta-17183) | SpecialRow |
| C8 | d/34559#c19945421 | none of ours (SAT, plus merged 10283 and 19475) | | |
| C9 | d/37994#c19945422 | 23070 (3×6, 5107, ¬≤7), 23069 (3×6, 5054, ¬≤8), 23329 (4×6, 808703, ¬≤8) by `RepPath.path`, with the paths (0, 1, 2; 1, 4, 2), (0, 1, 2; 1, 4, 0), (1, 3, 2; 1, 3, 2) | `L_meta_23070_false`, `L_meta_23069_false`, `L_meta_23329_false`, each one direct call of `RepPath.path` (`forced_23070`, `forced_23069`, `forced_23329`) | PostedInstances |
| 020 | d/38523 | `∃ π, IsResKRefutation 2 (PHP 4 3) π ∧ π.length ≤ 53` | `PEqualNP.ProofComplexity.ResTwoPHP43` | ResTwoPHP43 |
| 020 | same | an explicit certificate of 22 axioms and 31 derived lines, each checked by `decide +kernel` through a verified checker `chkK` | `cert` (definition), `hc` (`chkK 2 (axPHP 4 3) cert = true`), `hm`, `hl` (length ≤ 53), `chkK_sound`, `axPHP_sound` | ResTwoPHP43 |
| 021 | d/38185#c19952592 | M(8) = 19 and its consequences | search only (see below). The Lean link it uses is `crown_iff_th2` | CrownComposed |
| 022 | d/37994#c19952927 | L-meta-21036 ¬≤9, L-meta-20532 ¬≤8, L-meta-20407 ¬≤7 via `p6_lower`, with the listed paths | `L_meta_21036_false`, `L_meta_20532_false`, `L_meta_20407_false`; `L_meta_*_lower` (repSize ≥ 10, 9, 8) | P6Rows |
| 022 | same | r = 9, 8, 7, 9 (every line forced) | `r21036`, `r20532`, `r20407`, `r20989` | P6Rows |
| 022 | same | L-meta-20989 has no induced path c–x–a–y–b–z (`decide`); axioms: `propext` only | `no_p6_20989` (axioms confirmed: `[propext]`) | P6Rows |
| 023 | d/38224#c19956498 | Rep of planes: only the 2N + 1 of `plane_lower` is unmerged | `plane_lower` | PlaneLower |
| 023 | same | M(5) ≤ 10 needs `th2_extend`; crown = n + M(n) via `crown_iff_th2` | `th2_extend`, `crown_iff_th2` | CrownComposed |
| 024 | d/37997#c19956503 | docstrings fixed in 3aed240; names `bridge_2s`, no dual-rail lemma; `circuit_lower_of_rep_lower` and `bridge_needs_more_than_2N` without `+ 2`; `matching4_rep` within 32 | the package's three helper files are the 3aed240 blobs; `bridge_2s`, `circuit_lower_of_rep_lower`, `bridge_needs_more_than_2N`, `matching4_rep` | BridgeSharp (also SharedLower, PlaneLower) |
| 025 | d/37131#c19956508 | `shared_lower`; the two instances L-meta-9195 and the 4×5 graph with mask 39295 | `shared_lower`; `L_meta_9195_shared`, `L_meta_21021_false` | SharedLower; PostedInstances |
| 025 | same | "the same file also checks the 9195 mask read as a 4×6 graph" | `rep_4x6_7387710_false` (`¬ RepSizeAtMost … 10`, index `6 u + v`; `forced_4x6_7387710`) | PostedInstances |
| 026 | d/38185#c19956512 | `crown_iff_th2` turns Sergeev's 2n + Θ(√n) into crown = 3n + Θ(√n), if the gate model matches | `crown_iff_th2`; Sergeev's bound is literature, not Lean | CrownComposed |
| 027 | fork d/1#c19956516 | docstring fix 3aed240 on the three helpers; `bridge_2s` | the 3aed240 blobs; `bridge_2s` | SharedLower, PlaneLower, BridgeSharp |
| 034 | d/21642#c19978179 | `¬ RepSizeAtMost crown_8 26`, `repSize crown_8 = 27`; monotone "at least 2 of 8" needs 19 gates | `crown8_lower`, `repSize_crown8`, `circuitEightLower` (also `crown8_ge27`, `crown8_upper`) | ThresholdEight |
| 034 | same | crown_n ≥ 3n + 3 for n ≥ 8; crown_9 = 30; M(8) = 19 and M(9) = 21 | `crown_lower_3n3`, `repSize_crown9`, `m8_eq`, `m9_eq` (also `m9_lower`, `crown9_upper`) | ThresholdEightCor |
| 035 | d/38185#c19978200 | pointer: 021's search claims now Lean-checked except M(10) | as 034 | ThresholdEight, ThresholdEightCor |
| 036 | d/38185#c19979159 | M(10) = 24; `repSize crown_10 = 34`; `¬ RepSizeAtMost crown_10 33` | `circuitTenLower`, `m10_eq`, `crown10_ge34`, `crown10_lower`, `repSize_crown10` (`crown10_upper` restates merged 18262) | ThresholdTen |
| 037 | d/21642#c19979184 | pointer: M(10) = 24, crown_10 = 34 | as 036 | ThresholdTen |
| 038 | d/38185#c19979534 | crown_n ≥ 3n + 4 and M(n) ≥ 2n + 4 for n ≥ 10; the five-share count fails at n = 11 (Python LP, not Lean) | `crown_lower_3n4`, `m_lower_2n4` | ThresholdTenCor |
| 039 | d/38523#c19981779 | a third 51-line Res(2) refutation of PHP(4,3) (`∃ π, IsResKRefutation 2 (PHP 4 3) π ∧ π.length ≤ 51`); route bound (any refutation containing the hand-back's lines 1–31 with their inferences has ≥ 51 lines; paper + Python); restricted window search, no result | `PNPFork.res2_php43_51` | Pcx189 notes |
| 040 | d/21642#c19981789 | Lean replay of the L-pcx-189 hand-back's 51-line refutation; pointer to 039 | `PNPFork.res2_php43_handback51` | Pcx189 notes |
| 041 | d/21642#c19986982 | L-meta-19061 hand-back: with OR gates only (fan-in at most two), the 16-input one-hot binary encoder needs at least 22 gates, and 22 is reached; AND/OR reduction and searches are paper / solver only | `PNPFork.OrOnly22.or_only_encoder16_ge22`, `PNPFork.OrOnly22.or_only_encoder16_le22` | Encoder16 notes |
| 042 | d/21642#c19987361 | L-meta-18434 hand-back: the desk unit `RepSizeAtMost crown_10 33` is false; pointer to its exact negation | `crown10_lower` | ThresholdTen |
| 043 | d/21642#c19987759 (reply to 041) | the row/column encoder construction for every k: 2^(k+1) − 2k − 2 gates, exact for k ≤ 3 (solver) and for k = 4 with OR gates only | paper and solver; k = 4 OR-only as 041 | Encoder16 notes |
| 044 | d/21642#c19995015 (reply to FelixitoD's L-meta-19060 hand-back) | pointers: merged L-meta-25793 (k = 3 encoder with complements needs 14); the rows-and-columns construction gives 4, 14, 32; Losbarthos's reported local Lean proof of 32 at k = 4 (#33097, not merged) | upstream L-meta-25793; solver for k = 3 | none (pointer) |
| 045 | d/21642#c19997497 (reply to 041) | L-meta-19061: the 11-input core needs at least 14 gates, so the 16-input encoder needs at least 18 AND/OR gates (was 16) | one SAT solver (55-way split) plus the paper reduction; not Lean | Encoder16 notes (enc4.py, core_runs/) |
| 046 | d/21642#c20006445 | L-meta-18170 hand-back: no circuit found for majority of 7 in at most 19 AND/OR/NOT gates (annealing, exact SAT, window resynthesis on five 20-gate circuits); the merged rung is 20 (L-meta-18169) | search only; not Lean | none |
| 047 | d/21642#c20014202 (reply to 041) | L-meta-19061: the 11-input core needs at least 15 gates, so the 16-input encoder needs at least 19 AND/OR gates (was 18) | one SAT solver (symmetry split, 462 cases) plus the paper reduction; not Lean | Encoder16 notes (enc5.py, enc6.py, core_runs/core_G13_sym.log, core_G14_sym*) |
| 048 | d/21642#c20013948 | hand-back for L-meta-32026 (decoder: the 2 by 2 version is exactly 9 gates, no window of up to 6 gates shrinks the 23-gate circuit) and L-meta-9809 (19-edge graph: 25 = edges + cover − 1, no window of up to 7 gates shrinks) | search only; cites merged L_meta_32014 and L_meta_7848; not Lean | none |
| 049 | d/21642#c20015046 (reply to Zigler's c19941801) | independent check of L-meta-19528 (5 by 5, mask 3195660): with NOT there is no circuit of at most 10 gates, so the least size is 11 with or without NOT (the 11-gate AND/OR circuit is in the post) | solver only (CaDiCaL); the AND/OR bound is merged L-meta-9186; not Lean | none |
| 050 | d/21642#c20018471 (reply to our 048) | hand-back of L-meta-19222 (four 4 by 4 crowns, AND/OR, at most 42): the 43 is two copies of merged L-meta-17170 plus an OR; why that pairing cannot take four crowns; no window of up to 8 gates shrinks | solver only (CaDiCaL), window search; not Lean | none |
| 051 | d/21642#c20025627 | hand-back of L-meta-9348 (cover the 0-entries of the order-4 projective plane incidence matrix by at most 14 all-0 rectangles; desk best 15): 25,235 closed rectangles, max 36 (hyperoval with its 6 external lines); local search finds 15 in seconds, 14 gets no closer than 2 uncovered; integer program bound 11; fooling sets give at most 7 | search only (local search, HiGHS, CaDiCaL); not Lean | none |
| 052 | d/21642#c20030823 | hand-back of L-meta-17394 (two 4 by 4 crowns as one 8 by 8 graph, AND/OR, at most 20; merged L-meta-17170 has 21): a 20 keeping the 8 merge ORs needs a block of at most 12 gates right on the 36 merged patterns; exactly-12 search split into 56 cases, all hit 45-minute limits; no window of up to 8 gates shrinks | solver only (CaDiCaL), window search; not Lean

## Search only, not Lean

- **M(8) = 19** means no 18-gate monotone fan-in-2 circuit computes "at least 2 of 8" (post 021, d/38185#c19952592). **Superseded on 28 Nov:** M(8) = 19 and every consequence below are now Lean-checked, M(10) = 24 included (post 036, ThresholdTen) (post 034, d/21642#c19978179: `circuitEightLower`, `repSize_crown8` in ThresholdEight; `crown_lower_3n3`, `m8_eq`, `m9_eq`, `repSize_crown9` in ThresholdEightCor). The search record stays for reference. As originally posted, it comes from an exhaustive search. It is not Lean-checked and has no certificate. The evidence is on fork branch `th2-m8-search` at 2d9a049 (post 021 cites c3212dd), under `notes/th2-m8/`. Consequences, each conditional on M(8) ≥ 19:
  - crown_8 ≥ 27, so crown_8 = 27 (upper side: merged 18183 at 2×4);
  - crown_n ≥ 3n + 3 for n ≥ 8 (M(8) ≥ 19 + `crown_iff_th2` + the 18153 induction);
  - M(9) = 21 and crown_9 = 30 (upper side: 18183 at 3×3);
  - M(10) ∈ {23, 24}.

  The searches use M(5..7) = 10, 13, 16 in their pruning and also re-derive them.
- **Least sizes from SAT or exact search.** These cover the upper or witness side of every row in 001, 002, 004 (least 10 for 23314 and 21824), 005, 006, C1-C9 and 019 (small n). Where a Lean lower bound exists, it is listed above. The matching circuits are solver output, not Lean witnesses, except where a merged unit provides one.
- **Python surveys.**
  - 004: forced reads reach 141, and `p4_lower` 185, of 452 merged graphs; a "+2" check on 245 of 247.
  - 007: certificate conditions hold for 237 of 247 (corrected in 025).
  - R1: degree-5 family data, 6,343 gates at N = 2048.
  - 020: the restricted SAT search behind "why 50 looks hard".

## Not covered

- **003, the L-clb-033 proof** (d/37061). The Lean file is local and unpublished. It was not ported: the post itself says it is withheld by desk policy, since the circuit-lower-bounds program is parked and the unit cannot be leased. It is also outside the F4 list.
- **010's dual-rail lemma** `hasLitSize_of_hasCircuitSize` (`2 * s + 2`) and the name `bridge`. Neither is on any branch. Merged L-meta-9020 (`2 * s`) supersedes them, and `bridge_2s` uses it (011, 024).
- **Hand compositions with no Lean statement that names M(n).** These are M(5) = 10, M(6) = 13, M(7) = 16, M(n) ≥ 2n + 2 for n ≥ 7, M(N) ≤ 2N + 2(r + c) − 8, and M(n + 1) ≥ M(n) + 2 (017, 018, 021, 023, 026). Each is a one-line corollary of `crown_iff_th2` and merged units.
- **Merged-unit statements quoted in posts.** These are upstream, not in this package: 008, 011, 013, 014, the table in 018, 023, 024, C8, and C9's 20407, 20570 and 6078. Examples: 9019-9023, L12318, 18163, 18487, 18427, 19062, 19221, 20571, 25472 and `RepPath.path` itself.
- **Literature.** Jukna's lemma and RP 1.38, Chashkin's 2n − 1, and Sergeev's bounds (008, 014, 017, 023, 026).
- **Hand arguments.** 008 item 4 (distinguisher), 014 (the crown cannot pass 4N + O(√N)), R1's check of the `shared_lower` hypothesis, and 020's heuristic.
- **Derived numbers with no theorem.** 2N − 1 for unions of crowns via merged 20571 (023), 2N for planes via `RepPath.path` (013, 023; `plane_lower` implies it), the sideCost values (008, 011), and crown values at N = 512 (008, 024).
