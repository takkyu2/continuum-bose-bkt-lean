# Module Guide and Upstream Provenance

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Verification](Verification.md)

## Repository inventory

The formalization comprises **2,898 Lean 4.36.0 `module` files** totaling
**300,630 physical lines** (**13,876,985 bytes**). Every module outside
`Challenge.lean` and `Axioms.lean` is transitively imported by `Solution.lean`
(solution closure: **2,896** modules; **0** unreachable modules).

| Directory / file | Lean files | Physical lines | Bytes | Role |
| --- | ---: | ---: | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 1 | 979 | 91,433 | Independent specification importing only `Mathlib`; states all 121 public theorems with `by sorry` slots. |
| [`Solution.lean`](../Solution.lean) | 1 | 1,358 | 83,157 | Public proof entry point proving all 121 targets without importing `Challenge.lean`. |
| [`Axioms.lean`](../Axioms.lean) | 1 | 125 | 5,121 | `#print axioms` audit for all 121 public theorems in exact `comparator.json` order. |
| [`BoseGas2D/`](../BoseGas2D/) | 324 | 76,021 | 3,839,725 | Core 2D continuum definitions (`Definitions.lean`, `Kernel.lean`), planar dependent-mask / multiscale charge-repair library (`Planar/`, 33 files), and 2D unit-disk low/high-temperature & transition modules (`Gas/`, 289 files). |
| [`Gas/`](../Gas/) | 207 | 18,265 | 816,551 | 2D unit-disk extensions: vector twists, rigidity, Gaussian winding window, winding cycles, spatial moments, correlation length, logarithmic normal-threshold refinements, cycle floors, and all-temperature absence of BEC. |
| [`Bulk/`](../Bulk/) | 2,364 | 203,882 | 9,040,998 | Complete 3D continuum theory: periodic Dyson kernels, cubical currents, non-radial/dilated order, fixed-potential cold & thermal-scale superfluidity/BEC/cycles, near-ideal stiffness up to $(1 - \varepsilon) T_{\mathrm{id}}$, thermodynamic helicity envelopes and boundaries, normal phase, fixed-thermal-density activity/concentration, all-temperature upper envelopes, and Ewens / $\mathrm{PD}(1)$ / pinned-winding cycle limits. |
| **Total** | **2,898** | **300,630** | **13,876,985** | Longest file: `Solution.lean` (1,358 lines, well below Palomar's 10,000-line cap). |

## Upstream Apache-2.0 provenance

As recorded in [`NOTICE`](../NOTICE) and [`formalization.yaml`](../formalization.yaml),
portions of the foundational Lean code were ported to Lean 4.36.0 and adapted
from two Apache-2.0 repositories by Dave Goel:

1. [`paper_2d-bose-gas-bkt-superfluid-transition`](https://github.com/david44hello/paper_2d-bose-gas-bkt-superfluid-transition/tree/91290af982541184d09be8e12230f3aeb1fb5b36/lean):
   source for the 2D `BoseGas2D/` planar dependent-mask, multiscale charge-repair,
   and base Dyson/heat-kernel expansion modules (324 files in `BoseGas2D/` plus
   16 foundational files in `Gas/` carrying Dave Goel's Apache-2.0 copyright
   notice, adapted for Lean 4.36.0 and the high-density unit-disk model; no
   dilute 2D BKT theorem is assumed).
2. [`paper_bose-gas-superfluid-transition-temperature`](https://github.com/david44hello/paper_bose-gas-superfluid-transition-temperature/tree/b60c30fea75463ab0697bb4015136ac25c4b0455/lean):
   source for adapted 3D periodic heat-kernel, Trotter, and summation lemmas
   (274 foundational files in `Bulk/` carrying Dave Goel's Apache-2.0 copyright
   notice, plus adapted model definitions in `Challenge.lean`).

All remaining **2,283** Lean modules (191 in `Gas/`, 2,090 in `Bulk/`,
`Solution.lean`, and `Axioms.lean`) — establishing the high-density 2D
unit-disk BKT transition, all-temperature absence of 2D condensation, general
non-radial 3D cubical-current order, fixed-potential cold and thermal-scale
superfluidity/BEC/cycles, near-ideal directional stiffness up to
$(1 - \varepsilon) T_{\mathrm{id}}(\rho)$, thermodynamic boundary convergence
$T_\pm(\rho) / T_{\mathrm{id}}(\rho) \to 1$, all-temperature upper envelopes,
and unconditional, joint, stiffness-weighted, and central-winding-pinned
Ewens / $\mathrm{PD}(1)$ exchange-cycle limits — are newly developed here.

## Complete 121-theorem source map

### Two-dimensional targets (`BoseGas2D.Gas`, 32 theorems)

| # | Public theorem | Challenge | Solution | Primary proof module |
| ---: | --- | --- | --- | --- |
| 1 | `unit_disk_gibbs` | [L94](../Challenge.lean#L94) | [L80](../Solution.lean#L80) | [`Gas/Physics.lean`](../Gas/Physics.lean#L16) |
| 2 | `unit_disk_bkt` | [L106](../Challenge.lean#L106) | [L98](../Solution.lean#L98) | [`BoseGas2D/Gas/Transition.lean`](../BoseGas2D/Gas/Transition.lean#L54) |
| 3 | `unit_disk_isotropy` | [L111](../Challenge.lean#L111) | [L108](../Solution.lean#L108) | [`Gas/Angles.lean`](../Gas/Angles.lean#L174) |
| 4 | `unit_disk_diamagnetic` | [L116](../Challenge.lean#L116) | [L116](../Solution.lean#L116) | [`Gas/Free.lean`](../Gas/Free.lean#L61) |
| 5 | `unit_disk_rigidity` | [L121](../Challenge.lean#L121) | [L125](../Solution.lean#L125) | [`Gas/Rigidity.lean`](../Gas/Rigidity.lean#L62) |
| 6 | `unit_disk_winding_gaussian` | [L125](../Challenge.lean#L125) | [L135](../Solution.lean#L135) | [`Gas/WindPoint.lean`](../Gas/WindPoint.lean#L43) |
| 7 | `unit_disk_winding_points` | [L128](../Challenge.lean#L128) | [L142](../Solution.lean#L142) | [`Gas/WindBand.lean`](../Gas/WindBand.lean#L29) |
| 8 | `unit_disk_winding_window` | [L133](../Challenge.lean#L133) | [L152](../Solution.lean#L152) | [`Bulk/SheetWindow.lean`](../Bulk/SheetWindow.lean#L60) |
| 9 | `unit_disk_boxes` | [L139](../Challenge.lean#L139) | [L163](../Solution.lean#L163) | [`Bulk/SheetPhysical.lean`](../Bulk/SheetPhysical.lean#L15) |
| 10 | `unit_disk_winding_boost` | [L152](../Challenge.lean#L152) | [L187](../Solution.lean#L187) | [`Gas/HighBoost.lean`](../Gas/HighBoost.lean#L60) |
| 11 | `unit_disk_short_winding` | [L156](../Challenge.lean#L156) | [L195](../Solution.lean#L195) | [`Gas/LongWind.lean`](../Gas/LongWind.lean#L82) |
| 12 | `unit_disk_winding_cycles` | [L159](../Challenge.lean#L159) | [L201](../Solution.lean#L201) | [`Gas/WindCycles.lean`](../Gas/WindCycles.lean#L12) |
| 13 | `unit_disk_power_law` | [L163](../Challenge.lean#L163) | [L209](../Solution.lean#L209) | [`BoseGas2D/Gas/LowTemperature.lean`](../BoseGas2D/Gas/LowTemperature.lean#L66) |
| 14 | `unit_disk_constant_orbital` | [L170](../Challenge.lean#L170) | [L221](../Solution.lean#L221) | [`BoseGas2D/Gas/ConstantOrbital.lean`](../BoseGas2D/Gas/ConstantOrbital.lean#L126) |
| 15 | `unit_disk_maximal` | [L174](../Challenge.lean#L174) | [L230](../Solution.lean#L230) | [`Gas/Maximal.lean`](../Gas/Maximal.lean#L56) |
| 16 | `unit_disk_exponential_floor` | [L179](../Challenge.lean#L179) | [L238](../Solution.lean#L238) | [`Gas/TubeExponential.lean`](../Gas/TubeExponential.lean#L67) |
| 17 | `unit_disk_winding_floor` | [L182](../Challenge.lean#L182) | [L245](../Solution.lean#L245) | [`Gas/TubeAxis.lean`](../Gas/TubeAxis.lean#L85) |
| 18 | `unit_disk_cycle_exponential` | [L187](../Challenge.lean#L187) | [L254](../Solution.lean#L254) | [`Gas/TubeCycle.lean`](../Gas/TubeCycle.lean#L28) |
| 19 | `unit_disk_heat_floor` | [L190](../Challenge.lean#L190) | [L261](../Solution.lean#L261) | [`Gas/HotLength.lean`](../Gas/HotLength.lean#L31) |
| 20 | `unit_disk_normal_length` | [L193](../Challenge.lean#L193) | [L268](../Solution.lean#L268) | [`Gas/HotLength.lean`](../Gas/HotLength.lean#L40) |
| 21 | `unit_disk_low_moments` | [L196](../Challenge.lean#L196) | [L276](../Solution.lean#L276) | [`Gas/Length.lean`](../Gas/Length.lean#L49) |
| 22 | `unit_disk_normal_moments` | [L200](../Challenge.lean#L200) | [L287](../Solution.lean#L287) | [`Gas/HotMoments.lean`](../Gas/HotMoments.lean#L56) |
| 23 | `unit_disk_all_temperatures` | [L203](../Challenge.lean#L203) | [L294](../Solution.lean#L294) | [`Gas/AnyOrbital.lean`](../Gas/AnyOrbital.lean#L26) |
| 24 | `unit_disk_no_condensation` | [L206](../Challenge.lean#L206) | [L301](../Solution.lean#L301) | [`Gas/AnyOrbital.lean`](../Gas/AnyOrbital.lean#L93) |
| 25 | `unit_disk_normal` | [L212](../Challenge.lean#L212) | [L313](../Solution.lean#L313) | [`BoseGas2D/Gas/HighTemperature.lean`](../BoseGas2D/Gas/HighTemperature.lean#L218) |
| 26 | `unit_disk_log_normal` | [L219](../Challenge.lean#L219) | [L326](../Solution.lean#L326) | [`Gas/LogNormal.lean`](../Gas/LogNormal.lean#L57) |
| 27 | `unit_disk_corrected_normal` | [L223](../Challenge.lean#L223) | [L334](../Solution.lean#L334) | [`Gas/Correction.lean`](../Gas/Correction.lean#L65) |
| 28 | `unit_disk_normal_diagnostics` | [L226](../Challenge.lean#L226) | [L342](../Solution.lean#L342) | [`Gas/Diagnostics.lean`](../Gas/Diagnostics.lean#L54) |
| 29 | `unit_disk_upper_scale` | [L233](../Challenge.lean#L233) | [L354](../Solution.lean#L354) | [`Gas/LogNormal.lean`](../Gas/LogNormal.lean#L71) |
| 30 | `unit_disk_every_length` | [L235](../Challenge.lean#L235) | [L360](../Solution.lean#L360) | [`Gas/Cycles.lean`](../Gas/Cycles.lean#L10) |
| 31 | `unit_disk_long_cycles` | [L241](../Challenge.lean#L241) | [L369](../Solution.lean#L369) | [`Gas/LongCycles.lean`](../Gas/LongCycles.lean#L56) |
| 32 | `unit_disk_normal_cycles` | [L244](../Challenge.lean#L244) | [L378](../Solution.lean#L378) | [`Gas/Cycles.lean`](../Gas/Cycles.lean#L18) |

### Three-dimensional targets (`Bulk`, 89 theorems)

| # | Public theorem | Challenge | Solution | Primary proof module |
| ---: | --- | --- | --- | --- |
| 33 | `bulk_directional` | [L396](../Challenge.lean#L396) | [L393](../Solution.lean#L393) | [`Bulk/TwistFormula.lean`](../Bulk/TwistFormula.lean#L39) |
| 34 | `bulk_rigidity` | [L403](../Challenge.lean#L403) | [L406](../Solution.lean#L406) | [`Bulk/TwistRigidity.lean`](../Bulk/TwistRigidity.lean#L40) |
| 35 | `bulk_diagonal` | [L408](../Challenge.lean#L408) | [L417](../Solution.lean#L417) | [`Bulk/Density.lean`](../Bulk/Density.lean#L31) |
| 36 | `bulk_maximal` | [L410](../Challenge.lean#L410) | [L421](../Solution.lean#L421) | [`Bulk/Maximal.lean`](../Bulk/Maximal.lean#L58) |
| 37 | `bulk_simultaneous` | [L415](../Challenge.lean#L415) | [L428](../Solution.lean#L428) | [`Bulk/Macro.lean`](../Bulk/Macro.lean#L58) |
| 38 | `caps_nonradial` | [L421](../Challenge.lean#L421) | [L439](../Solution.lean#L439) | [`Bulk/Clipped.lean`](../Bulk/Clipped.lean#L33) |
| 39 | `caps_simultaneous` | [L422](../Challenge.lean#L422) | [L443](../Solution.lean#L443) | [`Bulk/Macro.lean`](../Bulk/Macro.lean#L75) |
| 40 | `bulk_short_range` | [L426](../Challenge.lean#L426) | [L451](../Solution.lean#L451) | [`Bulk/LocalRequirement.lean`](../Bulk/LocalRequirement.lean#L45) |
| 41 | `bulk_arbitrary` | [L432](../Challenge.lean#L432) | [L463](../Solution.lean#L463) | [`Bulk/DilateGeneral.lean`](../Bulk/DilateGeneral.lean#L21) |
| 42 | `bulk_winding_gaussian` | [L438](../Challenge.lean#L438) | [L473](../Solution.lean#L473) | [`Bulk/WindPoint.lean`](../Bulk/WindPoint.lean#L42) |
| 43 | `bulk_winding_cycles` | [L441](../Challenge.lean#L441) | [L479](../Solution.lean#L479) | [`Bulk/WindLow.lean`](../Bulk/WindLow.lean#L29) |
| 44 | `bulk_sector_events` | [L452](../Challenge.lean#L452) | [L496](../Solution.lean#L496) | [`Bulk/PinnedDilate.lean`](../Bulk/PinnedDilate.lean#L23) |
| 45 | `bulk_pinned_cycles` | [L457](../Challenge.lean#L457) | [L506](../Solution.lean#L506) | [`Bulk/PinnedCentral.lean`](../Bulk/PinnedCentral.lean#L43) |
| 46 | `bulk_partition_increment` | [L465](../Challenge.lean#L465) | [L517](../Solution.lean#L517) | [`Bulk/RatioChemical.lean`](../Bulk/RatioChemical.lean#L25) |
| 47 | `bulk_fixed_chemical` | [L469](../Challenge.lean#L469) | [L524](../Solution.lean#L524) | [`Bulk/RatioChemical.lean`](../Bulk/RatioChemical.lean#L33) |
| 48 | `bulk_fixed_cost` | [L475](../Challenge.lean#L475) | [L534](../Solution.lean#L534) | [`Bulk/DenseCost.lean`](../Bulk/DenseCost.lean#L20) |
| 49 | `bulk_fixed_energy` | [L481](../Challenge.lean#L481) | [L545](../Solution.lean#L545) | [`Bulk/DenseEnergy.lean`](../Bulk/DenseEnergy.lean#L43) |
| 50 | `bulk_fixed_order` | [L486](../Challenge.lean#L486) | [L555](../Solution.lean#L555) | [`Bulk/GapPhysical.lean`](../Bulk/GapPhysical.lean#L28) |
| 51 | `bulk_fixed_simultaneous` | [L493](../Challenge.lean#L493) | [L569](../Solution.lean#L569) | [`Bulk/GapSimultaneous.lean`](../Bulk/GapSimultaneous.lean#L21) |
| 52 | `bulk_fixed_exchange` | [L497](../Challenge.lean#L497) | [L579](../Solution.lean#L579) | [`Bulk/PackingPhysical.lean`](../Bulk/PackingPhysical.lean#L31) |
| 53 | `bulk_fixed_boxes` | [L501](../Challenge.lean#L501) | [L589](../Solution.lean#L589) | [`Bulk/ColdPhysical.lean`](../Bulk/ColdPhysical.lean#L18) |
| 54 | `bulk_fixed_uniform` | [L507](../Challenge.lean#L507) | [L603](../Solution.lean#L603) | [`Bulk/BatchPhysical.lean`](../Bulk/BatchPhysical.lean#L21) |
| 55 | `bulk_fixed_winding` | [L511](../Challenge.lean#L511) | [L613](../Solution.lean#L613) | [`Bulk/PinnedPhysicalWind.lean`](../Bulk/PinnedPhysicalWind.lean#L23) |
| 56 | `bulk_fixed_events` | [L520](../Challenge.lean#L520) | [L629](../Solution.lean#L629) | [`Bulk/PinnedFixed.lean`](../Bulk/PinnedFixed.lean#L17) |
| 57 | `bulk_fixed_pinned` | [L524](../Challenge.lean#L524) | [L639](../Solution.lean#L639) | [`Bulk/PinnedFixedCentral.lean`](../Bulk/PinnedFixedCentral.lean#L17) |
| 58 | `bulk_fixed_points` | [L530](../Challenge.lean#L530) | [L650](../Solution.lean#L650) | [`Bulk/ShiftFixed.lean`](../Bulk/ShiftFixed.lean#L20) |
| 59 | `bulk_fixed_log` | [L536](../Challenge.lean#L536) | [L662](../Solution.lean#L662) | [`Bulk/ShiftCycles.lean`](../Bulk/ShiftCycles.lean#L21) |
| 60 | `bulk_fixed_rare` | [L541](../Challenge.lean#L541) | [L673](../Solution.lean#L673) | [`Bulk/SurgeFixed.lean`](../Bulk/SurgeFixed.lean#L17) |
| 61 | `bulk_fixed_linear` | [L546](../Challenge.lean#L546) | [L685](../Solution.lean#L685) | [`Bulk/SurgeLinear.lean`](../Bulk/SurgeLinear.lean#L47) |
| 62 | `bulk_cycles_rare` | [L551](../Challenge.lean#L551) | [L696](../Solution.lean#L696) | [`Bulk/ManyFixed.lean`](../Bulk/ManyFixed.lean#L17) |
| 63 | `bulk_cycles_linear` | [L556](../Challenge.lean#L556) | [L710](../Solution.lean#L710) | [`Bulk/ManyLinear.lean`](../Bulk/ManyLinear.lean#L19) |
| 64 | `bulk_fixed_gaussian` | [L561](../Challenge.lean#L561) | [L723](../Solution.lean#L723) | [`Bulk/RotorFixed.lean`](../Bulk/RotorFixed.lean#L20) |
| 65 | `bulk_accessible_cycles` | [L567](../Challenge.lean#L567) | [L735](../Solution.lean#L735) | [`Bulk/RotorRanks.lean`](../Bulk/RotorRanks.lean#L16) |
| 66 | `bulk_winding_boost` | [L573](../Challenge.lean#L573) | [L749](../Solution.lean#L749) | [`Bulk/DriftLaw.lean`](../Bulk/DriftLaw.lean#L47) |
| 67 | `bulk_cycle_speed` | [L578](../Challenge.lean#L578) | [L756](../Solution.lean#L756) | [`Bulk/LapTypical.lean`](../Bulk/LapTypical.lean#L53) |
| 68 | `bulk_winding_mass` | [L581](../Challenge.lean#L581) | [L761](../Solution.lean#L761) | [`Bulk/LapTypical.lean`](../Bulk/LapTypical.lean#L22) |
| 69 | `bulk_boosted_cycles` | [L585](../Challenge.lean#L585) | [L768](../Solution.lean#L768) | [`Bulk/LapNear.lean`](../Bulk/LapNear.lean#L23) |
| 70 | `bulk_normal` | [L594](../Challenge.lean#L594) | [L784](../Solution.lean#L784) | [`Bulk/HighTemperature.lean`](../Bulk/HighTemperature.lean#L233) |
| 71 | `bulk_dilute` | [L600](../Challenge.lean#L600) | [L796](../Solution.lean#L796) | [`Bulk/Ideal.lean`](../Bulk/Ideal.lean#L40) |
| 72 | `bulk_uniform_normal` | [L607](../Challenge.lean#L607) | [L808](../Solution.lean#L808) | [`Bulk/ThermalNormal.lean`](../Bulk/ThermalNormal.lean#L19) |
| 73 | `bulk_two_phases` | [L611](../Challenge.lean#L611) | [L817](../Solution.lean#L817) | [`Bulk/ThermalPhases.lean`](../Bulk/ThermalPhases.lean#L36) |
| 74 | `bulk_pair_identity` | [L618](../Challenge.lean#L618) | [L833](../Solution.lean#L833) | [`Bulk/Cycles.lean`](../Bulk/Cycles.lean#L16) |
| 75 | `bulk_normal_cycles` | [L620](../Challenge.lean#L620) | [L837](../Solution.lean#L837) | [`Bulk/Cycles.lean`](../Bulk/Cycles.lean#L68) |
| 76 | `bulk_activity` | [L626](../Challenge.lean#L626) | [L848](../Solution.lean#L848) | [`Bulk/FugacityPhysical.lean`](../Bulk/FugacityPhysical.lean#L30) |
| 77 | `bulk_cycle_tail` | [L634](../Challenge.lean#L634) | [L861](../Solution.lean#L861) | [`Bulk/FugacityPhysical.lean`](../Bulk/FugacityPhysical.lean#L57) |
| 78 | `bulk_cycle_concentration` | [L638](../Challenge.lean#L638) | [L869](../Solution.lean#L869) | [`Bulk/EmpiricalPhysical.lean`](../Bulk/EmpiricalPhysical.lean#L29) |
| 79 | `bulk_pair_upper` | [L646](../Challenge.lean#L646) | [L882](../Solution.lean#L882) | [`Bulk/HalfUpper.lean`](../Bulk/HalfUpper.lean#L52) |
| 80 | `bulk_fixed_pair_upper` | [L649](../Challenge.lean#L649) | [L889](../Solution.lean#L889) | [`Bulk/HalfUpper.lean`](../Bulk/HalfUpper.lean#L61) |
| 81 | `bulk_cycle_convex` | [L652](../Challenge.lean#L652) | [L896](../Solution.lean#L896) | [`Bulk/CutUpper.lean`](../Bulk/CutUpper.lean#L36) |
| 82 | `bulk_cycle_moments` | [L657](../Challenge.lean#L657) | [L906](../Solution.lean#L906) | [`Bulk/CutUpper.lean`](../Bulk/CutUpper.lean#L52) |
| 83 | `bulk_cycle_excess` | [L661](../Challenge.lean#L661) | [L913](../Solution.lean#L913) | [`Bulk/CutUpper.lean`](../Bulk/CutUpper.lean#L68) |
| 84 | `bulk_uniform_pressure` | [L665](../Challenge.lean#L665) | [L921](../Solution.lean#L921) | [`Bulk/WarmPressure.lean`](../Bulk/WarmPressure.lean#L72) |
| 85 | `bulk_cycle_envelope` | [L671](../Challenge.lean#L671) | [L930](../Solution.lean#L930) | [`Bulk/RibbonEnvelope.lean`](../Bulk/RibbonEnvelope.lean#L39) |
| 86 | `bulk_moment_envelope` | [L677](../Challenge.lean#L677) | [L941](../Solution.lean#L941) | [`Bulk/RibbonCorollary.lean`](../Bulk/RibbonCorollary.lean#L46) |
| 87 | `bulk_excess_envelope` | [L682](../Challenge.lean#L682) | [L949](../Solution.lean#L949) | [`Bulk/RibbonCorollary.lean`](../Bulk/RibbonCorollary.lean#L62) |
| 88 | `bulk_pair_envelope` | [L686](../Challenge.lean#L686) | [L958](../Solution.lean#L958) | [`Bulk/RibbonCorollary.lean`](../Bulk/RibbonCorollary.lean#L91) |
| 89 | `bulk_fixed_pair_limit` | [L690](../Challenge.lean#L690) | [L966](../Solution.lean#L966) | [`Bulk/BrightPhysical.lean`](../Bulk/BrightPhysical.lean#L22) |
| 90 | `bulk_fixed_tag_limit` | [L694](../Challenge.lean#L694) | [L974](../Solution.lean#L974) | [`Bulk/PearlPhysical.lean`](../Bulk/PearlPhysical.lean#L56) |
| 91 | `bulk_fixed_ewens` | [L698](../Challenge.lean#L698) | [L983](../Solution.lean#L983) | [`Bulk/EwensFinite.lean`](../Bulk/EwensFinite.lean#L31) |
| 92 | `bulk_fixed_poisson_dirichlet` | [L711](../Challenge.lean#L711) | [L994](../Solution.lean#L994) | [`Bulk/RanksPhysical.lean`](../Bulk/RanksPhysical.lean#L30) |
| 93 | `bulk_fixed_joint_ranks` | [L717](../Challenge.lean#L717) | [L1006](../Solution.lean#L1006) | [`Bulk/GalePhysical.lean`](../Bulk/GalePhysical.lean#L47) |
| 94 | `bulk_fixed_response_cycles` | [L724](../Challenge.lean#L724) | [L1017](../Solution.lean#L1017) | [`Bulk/GustPhysical.lean`](../Bulk/GustPhysical.lean#L51) |
| 95 | `bulk_fixed_pinned_pair_limit` | [L731](../Challenge.lean#L731) | [L1030](../Solution.lean#L1030) | [`Bulk/AgatePair.lean`](../Bulk/AgatePair.lean#L20) |
| 96 | `bulk_fixed_pinned_ranks` | [L737](../Challenge.lean#L737) | [L1040](../Solution.lean#L1040) | [`Bulk/OpalPhysical.lean`](../Bulk/OpalPhysical.lean#L19) |
| 97 | `bulk_thermal_chemical` | [L745](../Challenge.lean#L745) | [L1052](../Solution.lean#L1052) | [`Bulk/BathPhysical.lean`](../Bulk/BathPhysical.lean#L19) |
| 98 | `bulk_local_short_cycles` | [L750](../Challenge.lean#L750) | [L1060](../Solution.lean#L1060) | [`Bulk/ShorePhysical.lean`](../Bulk/ShorePhysical.lean#L22) |
| 99 | `bulk_short_cycles` | [L761](../Challenge.lean#L761) | [L1075](../Solution.lean#L1075) | [`Bulk/ShorePhysical.lean`](../Bulk/ShorePhysical.lean#L54) |
| 100 | `bulk_occupation_source` | [L768](../Challenge.lean#L768) | [L1085](../Solution.lean#L1085) | [`Bulk/SurfFinite.lean`](../Bulk/SurfFinite.lean#L28) |
| 101 | `bulk_occupation_envelope` | [L771](../Challenge.lean#L771) | [L1091](../Solution.lean#L1091) | [`Bulk/SurfPhysical.lean`](../Bulk/SurfPhysical.lean#L20) |
| 102 | `bulk_chain_loss` | [L776](../Challenge.lean#L776) | [L1098](../Solution.lean#L1098) | [`Bulk/CoveChain.lean`](../Bulk/CoveChain.lean#L36) |
| 103 | `bulk_excess_chemical` | [L782](../Challenge.lean#L782) | [L1106](../Solution.lean#L1106) | [`Bulk/CovePhysical.lean`](../Bulk/CovePhysical.lean#L21) |
| 104 | `bulk_density_return` | [L788](../Challenge.lean#L788) | [L1116](../Solution.lean#L1116) | [`Bulk/ReefReturn.lean`](../Bulk/ReefReturn.lean#L19) |
| 105 | `bulk_uniform_chemical` | [L795](../Challenge.lean#L795) | [L1125](../Solution.lean#L1125) | [`Bulk/ReefPhysical.lean`](../Bulk/ReefPhysical.lean#L20) |
| 106 | `bulk_local_density` | [L802](../Challenge.lean#L802) | [L1137](../Solution.lean#L1137) | [`Bulk/CurrentPhysical.lean`](../Bulk/CurrentPhysical.lean#L22) |
| 107 | `bulk_local_lower` | [L813](../Challenge.lean#L813) | [L1152](../Solution.lean#L1152) | [`Bulk/DunePhysical.lean`](../Bulk/DunePhysical.lean#L17) |
| 108 | `bulk_local_packing` | [L822](../Challenge.lean#L822) | [L1165](../Solution.lean#L1165) | [`Bulk/FenPhysical.lean`](../Bulk/FenPhysical.lean#L17) |
| 109 | `bulk_local_long_packing` | [L838](../Challenge.lean#L838) | [L1183](../Solution.lean#L1183) | [`Bulk/TidePhysical.lean`](../Bulk/TidePhysical.lean#L19) |
| 110 | `bulk_local_segments` | [L852](../Challenge.lean#L852) | [L1202](../Solution.lean#L1202) | [`Bulk/DockPhysical.lean`](../Bulk/DockPhysical.lean#L24) |
| 111 | `bulk_confined_segments` | [L868](../Challenge.lean#L868) | [L1224](../Solution.lean#L1224) | [`Bulk/LockPhysical.lean`](../Bulk/LockPhysical.lean#L34) |
| 112 | `bulk_thermal_cycles` | [L885](../Challenge.lean#L885) | [L1249](../Solution.lean#L1249) | [`Bulk/JunctionCycles.lean`](../Bulk/JunctionCycles.lean#L67) |
| 113 | `bulk_uniform_thermal_cycles` | [L891](../Challenge.lean#L891) | [L1259](../Solution.lean#L1259) | [`Bulk/JunctionCycles.lean`](../Bulk/JunctionCycles.lean#L78) |
| 114 | `bulk_thermal_stiffness` | [L896](../Challenge.lean#L896) | [L1268](../Solution.lean#L1268) | [`Bulk/CordResult.lean`](../Bulk/CordResult.lean#L38) |
| 115 | `bulk_thermal_condensation` | [L900](../Challenge.lean#L900) | [L1274](../Solution.lean#L1274) | [`Bulk/LobbyThermal.lean`](../Bulk/LobbyThermal.lean#L40) |
| 116 | `bulk_uniform_thermal_stiffness` | [L904](../Challenge.lean#L904) | [L1280](../Solution.lean#L1280) | [`Bulk/BundlesResult.lean`](../Bulk/BundlesResult.lean#L18) |
| 117 | `bulk_critical_packing` | [L924](../Challenge.lean#L924) | [L1293](../Solution.lean#L1293) | [`Bulk/ReturnsPhysical.lean`](../Bulk/ReturnsPhysical.lean#L18) |
| 118 | `bulk_near_ideal_long_packing` | [L940](../Challenge.lean#L940) | [L1311](../Solution.lean#L1311) | [`Bulk/NearIdealPacking.lean`](../Bulk/NearIdealPacking.lean#L25) |
| 119 | `bulk_near_ideal_stiffness` | [L957](../Challenge.lean#L957) | [L1330](../Solution.lean#L1330) | [`Bulk/NearIdealStiffness.lean`](../Bulk/NearIdealStiffness.lean#L37) |
| 120 | `bulk_helicity_envelopes` | [L965](../Challenge.lean#L965) | [L1340](../Solution.lean#L1340) | [`Bulk/HelicityLimit.lean`](../Bulk/HelicityLimit.lean#L34) |
| 121 | `bulk_dilute_boundaries` | [L971](../Challenge.lean#L971) | [L1348](../Solution.lean#L1348) | [`Bulk/HelicityLimit.lean`](../Bulk/HelicityLimit.lean#L47) |
