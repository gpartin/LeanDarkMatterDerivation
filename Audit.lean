/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: G. D. Partin
-/

import Mathlib.Util.AssertNoSorry
import LeanDarkMatterDerivation

open Lean Meta Elab Command

private meta def allowedFoundationAxiom (name : Name) : Bool :=
  name == ``propext || name == ``Classical.choice || name == ``Quot.sound

run_cmd do
  let expected : List String := ["LeanDarkMatterDerivation",
    "LeanDarkMatterDerivation.Bands",
    "LeanDarkMatterDerivation.Base",
    "LeanDarkMatterDerivation.Bath",
    "LeanDarkMatterDerivation.Bend",
    "LeanDarkMatterDerivation.Budget",
    "LeanDarkMatterDerivation.Clearance",
    "LeanDarkMatterDerivation.ClockTolerance",
    "LeanDarkMatterDerivation.Coefficients",
    "LeanDarkMatterDerivation.Columns",
    "LeanDarkMatterDerivation.Departure",
    "LeanDarkMatterDerivation.Energy",
    "LeanDarkMatterDerivation.Flow",
    "LeanDarkMatterDerivation.Jet",
    "LeanDarkMatterDerivation.Launch",
    "LeanDarkMatterDerivation.Ledger",
    "LeanDarkMatterDerivation.Lift",
    "LeanDarkMatterDerivation.Memory",
    "LeanDarkMatterDerivation.Origin",
    "LeanDarkMatterDerivation.Passage",
    "LeanDarkMatterDerivation.Patch",
    "LeanDarkMatterDerivation.Planes",
    "LeanDarkMatterDerivation.Probe",
    "LeanDarkMatterDerivation.Record",
    "LeanDarkMatterDerivation.Return",
    "LeanDarkMatterDerivation.Scale",
    "LeanDarkMatterDerivation.Share",
    "LeanDarkMatterDerivation.Signal",
    "LeanDarkMatterDerivation.Signs",
    "LeanDarkMatterDerivation.Silence",
    "LeanDarkMatterDerivation.SpatialRow",
    "LeanDarkMatterDerivation.Trace",
    "LeanDarkMatterDerivation.Transport",
    "LeanDarkMatterDerivation.Volume",
    "LeanDarkMatterDerivation.Wake",
    "LeanDarkMatterDerivation.Front",
    "LeanDarkMatterDerivation.Kernel",
    "LeanDarkMatterDerivation.Impulse",
    "LeanDarkMatterDerivation.Contrast",
    "LeanDarkMatterDerivation.Tag",
    "LeanDarkMatterDerivation.Residue",
    "LeanDarkMatterDerivation.PointResult",
    "LeanDarkMatterDerivation.Parity",
    "LeanDarkMatterDerivation.Tail",
    "LeanDarkMatterDerivation.Aligned",
    "LeanDarkMatterDerivation.Kick",
    "LeanDarkMatterDerivation.Decoder",
    "LeanDarkMatterDerivation.Meter",
    "LeanDarkMatterDerivation.Rates",
    "LeanDarkMatterDerivation.Response",
    "LeanDarkMatterDerivation.Compensation",
    "LeanDarkMatterDerivation.Excess",
    "LeanDarkMatterDerivation.Exterior",
    "LeanDarkMatterDerivation.Match",
    "LeanDarkMatterDerivation.Receiver",
    "LeanDarkMatterDerivation.Ticks",
    "LeanDarkMatterDerivation.Margin",
    "LeanDarkMatterDerivation.VersionOne",
    "LeanDarkMatterDerivation.Intensity",
    "LeanDarkMatterDerivation.Boundary",
    "LeanDarkMatterDerivation.Shell",
    "LeanDarkMatterDerivation.Frontier",
    "LeanDarkMatterDerivation.Enclosure",
    "LeanDarkMatterDerivation.Budget2",
    "LeanDarkMatterDerivation.Collective",
    "LeanDarkMatterDerivation.SharedCut",
    "LeanDarkMatterDerivation.PatchMeter",
    "LeanDarkMatterDerivation.PatchRates",
    "LeanDarkMatterDerivation.PatchTest",
    "LeanDarkMatterDerivation.SheetGeometry",
    "LeanDarkMatterDerivation.SheetBalance",
    "LeanDarkMatterDerivation.Through",
    "LeanDarkMatterDerivation.Duo",
    "LeanDarkMatterDerivation.Interface",
    "LeanDarkMatterDerivation.Transfer",
    "LeanDarkMatterDerivation.Inward",
    "LeanDarkMatterDerivation.Net",
    "LeanDarkMatterDerivation.FlatTest",
    "LeanDarkMatterDerivation.Persistence",
    "LeanDarkMatterDerivation.Hold",
    "LeanDarkMatterDerivation.MeasuredShift",
    "LeanDarkMatterDerivation.SheetClock",
    "LeanDarkMatterDerivation.SheetResult",
    "LeanDarkMatterDerivation.SheetAudit",
    "LeanDarkMatterDerivation.CompactPhase",
    "LeanDarkMatterDerivation.CompactCone",
    "LeanDarkMatterDerivation.CompactMeter",
    "LeanDarkMatterDerivation.CompactSource",
    "LeanDarkMatterDerivation.CompactLoading",
    "LeanDarkMatterDerivation.CompactSign",
    "LeanDarkMatterDerivation.CompactReference",
    "LeanDarkMatterDerivation.CompactGravity",
    "LeanDarkMatterDerivation.CompactCost",
    "LeanDarkMatterDerivation.CompactEdge",
    "LeanDarkMatterDerivation.CompactResult",
    "LeanDarkMatterDerivation.CompactDelay",
    "LeanDarkMatterDerivation.RingAxis",
    "LeanDarkMatterDerivation.RingSource",
    "LeanDarkMatterDerivation.RingStencil",
    "LeanDarkMatterDerivation.RingMasks",
    "LeanDarkMatterDerivation.RingResponse",
    "LeanDarkMatterDerivation.RingArea",
    "LeanDarkMatterDerivation.RingMeter",
    "LeanDarkMatterDerivation.RingLoop",
    "LeanDarkMatterDerivation.RingExterior",
    "LeanDarkMatterDerivation.RingBudget",
    "LeanDarkMatterDerivation.RingClock",
    "LeanDarkMatterDerivation.RingMirror",
    "LeanDarkMatterDerivation.RingResult",
    "LeanDarkMatterDerivation.ReturnAlgebra",
    "LeanDarkMatterDerivation.ReturnForce",
    "LeanDarkMatterDerivation.ReturnMasks",
    "LeanDarkMatterDerivation.ReturnAxis",
    "LeanDarkMatterDerivation.ReturnCuts",
    "LeanDarkMatterDerivation.ReturnReadout",
    "LeanDarkMatterDerivation.ReturnPath",
    "LeanDarkMatterDerivation.ReturnResult",
    "LeanDarkMatterDerivation.PlaneData",
    "LeanDarkMatterDerivation.PlaneFields",
    "LeanDarkMatterDerivation.PlaneSupport",
    "LeanDarkMatterDerivation.PlaneScale",
    "LeanDarkMatterDerivation.PlaneNumbers",
    "LeanDarkMatterDerivation.PlaneResult",
    "LeanDarkMatterDerivation.WakeBalance",
    "LeanDarkMatterDerivation.WakeCoeff",
    "LeanDarkMatterDerivation.WakeCriterion",
    "LeanDarkMatterDerivation.WakeCut",
    "LeanDarkMatterDerivation.WakeInput",
    "LeanDarkMatterDerivation.WakeMotion",
    "LeanDarkMatterDerivation.WakeResult",
    "LeanDarkMatterDerivation.WakeScale",
    "LeanDarkMatterDerivation.WakeSource",
    "LeanDarkMatterDerivation.WakeSupport",
    "LeanDarkMatterDerivation.WakeValues",
    "LeanDarkMatterDerivation.WakeWitness",
    "LeanDarkMatterDerivation.ExteriorCheck",
    "LeanDarkMatterDerivation.MemoryBoundary",
    "LeanDarkMatterDerivation.MemoryChecks",
    "LeanDarkMatterDerivation.MemoryCut",
    "LeanDarkMatterDerivation.MemoryFlow",
    "LeanDarkMatterDerivation.MemoryLedger",
    "LeanDarkMatterDerivation.MemoryLocal",
    "LeanDarkMatterDerivation.MemoryRegion",
    "LeanDarkMatterDerivation.Rebound",
    "LeanDarkMatterDerivation.ReturnShare",
    "LeanDarkMatterDerivation.StageThree",
    "LeanDarkMatterDerivation.CostData",
    "LeanDarkMatterDerivation.CostFields",
    "LeanDarkMatterDerivation.CostIdentity",
    "LeanDarkMatterDerivation.CostLast",
    "LeanDarkMatterDerivation.CostScale",
    "LeanDarkMatterDerivation.MaterialClock",
    "LeanDarkMatterDerivation.Observation",
    "LeanDarkMatterDerivation.ReportBound",
    "LeanDarkMatterDerivation.StageFour",
    "LeanDarkMatterDerivation.LiveScale",
    "LeanDarkMatterDerivation.LiveBounds",
    "LeanDarkMatterDerivation.FlatReference",
    "LeanDarkMatterDerivation.SpatialScale",
    "LeanDarkMatterDerivation.Ambiguity",
    "LeanDarkMatterDerivation.LiveResult",
    "LeanDarkMatterDerivation.TimeRecord",
    "LeanDarkMatterDerivation.TransverseEnergy",
    "LeanDarkMatterDerivation.CalibrationVerdict",
    "LeanDarkMatterDerivation.RowGeometry",
    "LeanDarkMatterDerivation.RowLaw",
    "LeanDarkMatterDerivation.RowCone",
    "LeanDarkMatterDerivation.RowLaunch",
    "LeanDarkMatterDerivation.RowArithmetic",
    "LeanDarkMatterDerivation.RowEncode",
    "LeanDarkMatterDerivation.RowBounds",
    "LeanDarkMatterDerivation.RowMeter",
    "LeanDarkMatterDerivation.RowScale",
    "LeanDarkMatterDerivation.RowResult",
    "LeanDarkMatterDerivation.RowCost",
    "LeanDarkMatterDerivation.RowMatch",
    "LeanDarkMatterDerivation.RowVerdict",
    "LeanDarkMatterDerivation.RecoveryLaw",
    "LeanDarkMatterDerivation.RecoveryBulk",
    "LeanDarkMatterDerivation.RecoveryFront",
    "LeanDarkMatterDerivation.RecoverySmall",
    "LeanDarkMatterDerivation.RecoveryWide",
    "LeanDarkMatterDerivation.RecoveryTime",
    "LeanDarkMatterDerivation.RecoveryRate",
    "LeanDarkMatterDerivation.RecoveryResult",
    "LeanDarkMatterDerivation.RecoveryExterior",
    "LeanDarkMatterDerivation.ReloadLaw",
    "LeanDarkMatterDerivation.ReloadEncode",
    "LeanDarkMatterDerivation.ReloadCheck",
    "LeanDarkMatterDerivation.ReloadRead",
    "LeanDarkMatterDerivation.ReloadProfile",
    "LeanDarkMatterDerivation.ReloadBounds",
    "LeanDarkMatterDerivation.ReloadGradient",
    "LeanDarkMatterDerivation.ReloadOutside",
    "LeanDarkMatterDerivation.ReloadMeter",
    "LeanDarkMatterDerivation.ReloadFlow",
    "LeanDarkMatterDerivation.ReloadEnergy",
    "LeanDarkMatterDerivation.ReloadSpatial",
    "LeanDarkMatterDerivation.ReloadRelease",
    "LeanDarkMatterDerivation.ReloadVerdict",
    "LeanDarkMatterDerivation.DynamicClock",
    "LeanDarkMatterDerivation.DynamicLedger",
    "LeanDarkMatterDerivation.DynamicFinite",
    "LeanDarkMatterDerivation.DynamicPersistence",
    "LeanDarkMatterDerivation.DynamicPulse",
    "LeanDarkMatterDerivation.DynamicTest",
    "LeanDarkMatterDerivation.DynamicCompare",
    "LeanDarkMatterDerivation.DynamicObserver",
    "LeanDarkMatterDerivation.DynamicVerdict",
    "LeanDarkMatterDerivation.WakeFields",
    "LeanDarkMatterDerivation.Witness"]
  let env ← getEnv
  for m in expected do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : moduleIdx in *...env.header.moduleNames.size do
    let moduleName := env.header.moduleNames[moduleIdx]
    if expected.contains moduleName.toString then
      logInfo m!"LeanDarkMatterDerivation_AUDITED_MODULE {moduleName}"
      let moduleData := env.header.moduleData[moduleIdx]!
      for h : declarationIdx in *...moduleData.constNames.size do
        let name := moduleData.constNames[declarationIdx]
        let some _info := env.find? name |
          throwError "production declaration missing from environment: {name}"
        let axioms ← Lean.collectAxioms name
        if axioms.contains name then
          throwError "custom axiom declaration in production module: {name}"
        if axioms.contains ``sorryAx then
          throwError "production declaration contains sorry: {name}"
        for axiomName in axioms do
          unless allowedFoundationAxiom axiomName do
            throwError
              "production declaration {name} depends on nonstandard axiom: {axiomName}"
  logInfo "LeanDarkMatterDerivation_ENVIRONMENT_AUDIT_PASS"

#print axioms Dent.passage_and_cost
#print axioms Dent.balance
#print axioms Dent.bath_step
#print axioms Dent.bath_dent
#print axioms Dent.accumulated
#print axioms Dent.bare_rebound
#print axioms Dent.no_quiet_exit
#print axioms Dent.Late.commute
#print axioms Dent.Late.weak_step
#print axioms Dent.Late.projected
#print axioms Dent.Late.simultaneous
#print axioms Dent.Late.later_departure
#print axioms Dent.Late.memory_after_departure
#print axioms Dent.Spatial.planar_obstruction
#print axioms Dent.Spatial.pair_lap
#print axioms Dent.Spatial.lift
#print axioms Dent.Spatial.check8
#print axioms Dent.Spatial.radial
#print axioms Dent.Spatial.phase_window
#print axioms Dent.Spatial.mostly_spring
#print axioms Dent.Spatial.survives
#print axioms Dent.Spatial.extended_dent_after_passage
#print axioms Dent.Spatial.unmarked_control
#print axioms Dent.Spatial.wrong_sign
#print axioms Dent.Point.cone
#print axioms Dent.Point.edge_front
#print axioms Dent.Point.central4
#print axioms Dent.Point.center4
#print axioms Dent.Point.load_floor
#print axioms Dent.Point.point_launch
#print axioms Dent.Point.outward_loaded_peak
#print axioms Dent.Point.no_tag_node
#print axioms Dent.Point.finite_horizon
#print axioms Dent.Inference.aligned_step
#print axioms Dent.Inference.native_free
#print axioms Dent.Inference.release
#print axioms Dent.Inference.calibrated
#print axioms Dent.Inference.point_calibration
#print axioms Dent.Inference.measured
#print axioms Dent.Inference.rates
#print axioms Dent.Inference.atCenter
#print axioms Dent.Inference.sum_zero
#print axioms Dent.Inference.order
#print axioms Dent.Inference.comparison
#print axioms Dent.Inference.residual_clock_bias
#print axioms Dent.Inference.exists_local_excess
#print axioms Dent.Inference.propagate
#print axioms Dent.Inference.finite_support
#print axioms Dent.Inference.zero_tail
#print axioms Dent.Inference.point_no_tail
#print axioms Dent.Inference.control_energy
#print axioms Dent.Inference.match_source
#print axioms Dent.Inference.local_clock_excess_with_calibration
#print axioms Dent.Inference.recover
#print axioms Dent.Inference.gain_cancel
#print axioms Dent.Inference.sensor_pair
#print axioms Dent.Inference.center_estimate
#print axioms Dent.Inference.ticking
#print axioms Dent.Inference.identifies
#print axioms Dent.Inference.distinguish
#print axioms Dent.Inference.second_live
#print axioms Dent.Inference.error_budget
#print axioms Dent.Inference.reliable
#print axioms Dent.Inference.both_noise
#print axioms Dent.Inference.stable_window
#print axioms Dent.Inference.material_window
#print axioms Dent.Inference.material_clock_inference
#print axioms Dent.Inference.Timing.crossing
#print axioms Dent.Inference.Timing.gap_rate
#print axioms Dent.Inference.Timing.common
#print axioms Dent.Inference.Timing.timing_bound
#print axioms Dent.Inference.Timing.active
#print axioms Dent.Inference.Timing.robust_bias
#print axioms Dent.Inference.Timing.opposite
#print axioms Dent.Inference.scalar_read
#print axioms Dent.Inference.scalar_history
#print axioms Dent.Inference.scalar_estimate
#print axioms Dent.Inference.scalar_witness
#print axioms Dent.Inference.Region.boundary
#print axioms Dent.Inference.Region.flat_cut
#print axioms Dent.Inference.Region.spread
#print axioms Dent.Inference.Region.drive
#print axioms Dent.Inference.Region.sustained
#print axioms Dent.Inference.Region.no_flow
#print axioms Dent.Inference.Region.many_sites
#print axioms Dent.Inference.Region.kick3
#print axioms Dent.Inference.Region.tally
#print axioms Dent.Inference.Region.margins
#print axioms Dent.Inference.Region.reported
#print axioms Dent.Inference.Region.patch_excess
#print axioms Dent.Inference.Region.frozen_moment
#print axioms Dent.Sheets.free_carrier
#print axioms Dent.Sheets.maintained
#print axioms Dent.Sheets.coupled_step
#print axioms Dent.Sheets.coupled_free
#print axioms Dent.Sheets.tracer_balance
#print axioms Dent.Sheets.rest
#print axioms Dent.Sheets.incoming
#print axioms Dent.Sheets.weights
#print axioms Dent.Sheets.outside
#print axioms Dent.Sheets.new_dent
#print axioms Dent.Sheets.inward_sign
#print axioms Dent.Sheets.displacement
#print axioms Dent.Sheets.small_signal
#print axioms Dent.Sheets.finite_hold
#print axioms Dent.Sheets.clock_bridge
#print axioms Dent.Sheets.threshold
#print axioms Dent.Sheets.trials
#print axioms Dent.Sheets.existence
#print axioms Dent.Sheets.paired
#print axioms Dent.Sheets.local_shift_with_cancellation
#print axioms Dent.Compact.phase_lap
#print axioms Dent.Compact.reduced
#print axioms Dent.Compact.core
#print axioms Dent.Compact.finite
#print axioms Dent.Compact.same
#print axioms Dent.Compact.signal_eq
#print axioms Dent.Compact.compensated
#print axioms Dent.Compact.law
#print axioms Dent.Compact.separation
#print axioms Dent.Compact.equal_energy
#print axioms Dent.Compact.start_quiet
#print axioms Dent.Compact.distinction
#print axioms Dent.Compact.loading
#print axioms Dent.Compact.external
#print axioms Dent.Compact.early
#print axioms Dent.Compact.unbiased
#print axioms Dent.Compact.source_energy
#print axioms Dent.Compact.negative_reading
#print axioms Dent.Compact.actual_cost
#print axioms Dent.Compact.edge_transport
#print axioms Dent.Compact.integrated
#print axioms Dent.Compact.overlap
#print axioms Dent.Compact.deficit
#print axioms Dent.Compact.compact_comparison
#print axioms Dent.Compact.delay
#print axioms Dent.Compact.before_front
#print axioms Dent.Ring.preserve
#print axioms Dent.Ring.dark_axis
#print axioms Dent.Ring.free
#print axioms Dent.Ring.axial
#print axioms Dent.Ring.matched_energy
#print axioms Dent.Ring.stencil_ok
#print axioms Dent.Ring.spatial
#print axioms Dent.Ring.twice
#print axioms Dent.Ring.expansions
#print axioms Dent.Ring.response
#print axioms Dent.Ring.interference
#print axioms Dent.Ring.projected
#print axioms Dent.Ring.readout
#print axioms Dent.Ring.universal
#print axioms Dent.Ring.sign
#print axioms Dent.Ring.turns
#print axioms Dent.Ring.early_quiet
#print axioms Dent.Ring.reference
#print axioms Dent.Ring.cancellation
#print axioms Dent.Ring.off_axis
#print axioms Dent.Ring.per_site
#print axioms Dent.Ring.accounting
#print axioms Dent.Ring.sum_reading
#print axioms Dent.Ring.comparison
#print axioms Dent.Ring.reversed
#print axioms Dent.Ring.direction_blind
#print axioms Dent.Ring.equal_response
#print axioms Dent.Ring.ring_test
#print axioms Dent.Ring.Return.probe_ok
#print axioms Dent.Ring.Return.chi_ok
#print axioms Dent.Ring.Return.c3_ok
#print axioms Dent.Ring.Return.u3_ok
#print axioms Dent.Ring.Return.u4_ok
#print axioms Dent.Ring.Return.c4_ok
#print axioms Dent.Ring.Return.cuts
#print axioms Dent.Ring.Return.orders
#print axioms Dent.Ring.Return.scaled
#print axioms Dent.Ring.Return.clock_scaled
#print axioms Dent.Ring.Return.return_path
#print axioms Dent.Ring.Return.inward_bounds
#print axioms Dent.Ring.Return.clock_order
#print axioms Dent.Ring.Return.return_test
#print axioms Dent.Ring.Plane.share_id
#print axioms Dent.Ring.Plane.p3
#print axioms Dent.Ring.Plane.b3
#print axioms Dent.Ring.Plane.b4
#print axioms Dent.Ring.Plane.crossing
#print axioms Dent.Ring.Plane.support_u
#print axioms Dent.Ring.Plane.finite_plane
#print axioms Dent.Ring.Plane.plane_scaled
#print axioms Dent.Ring.Plane.early
#print axioms Dent.Ring.Plane.spin3W
#print axioms Dent.Ring.Plane.spin3E
#print axioms Dent.Ring.Plane.one3W
#print axioms Dent.Ring.Plane.one3E
#print axioms Dent.Ring.Plane.spin4W
#print axioms Dent.Ring.Plane.spin4E
#print axioms Dent.Ring.Plane.one4W
#print axioms Dent.Ring.Plane.one4E
#print axioms Dent.Ring.Plane.bounds
#print axioms Dent.Ring.Plane.remainder
#print axioms Dent.Ring.Plane.plane_test
#print axioms Dent.WakeTest.split_current
#print axioms Dent.WakeTest.gain_iff
#print axioms Dent.WakeTest.response
#print axioms Dent.WakeTest.sign_rule
#print axioms Dent.WakeTest.pair_threshold
#print axioms Dent.WakeTest.gone
#print axioms Dent.WakeTest.same_probe
#print axioms Dent.WakeTest.prepared
#print axioms Dent.WakeTest.free_launch
#print axioms Dent.WakeTest.zeroP
#print axioms Dent.WakeTest.advanced_ok
#print axioms Dent.WakeTest.finite_cut
#print axioms Dent.WakeTest.condition
#print axioms Dent.WakeTest.small_next
#print axioms Dent.WakeTest.internal_zero
#print axioms Dent.WakeTest.gain
#print axioms Dent.WakeTest.blank
#print axioms Dent.WakeTest.residual
#print axioms Dent.WakeTest.matched
#print axioms Dent.WakeTest.identical
#print axioms Dent.WakeTest.late_scale
#print axioms Dent.WakeTest.departure
#print axioms Dent.WakeTest.one_inside
#print axioms Dent.WakeTest.ledger
#print axioms Dent.WakeTest.dented
#print axioms Dent.WakeTest.control
#print axioms Dent.WakeTest.generated
#print axioms Dent.WakeTest.at_release
#print axioms Dent.WakeTest.same_start
#print axioms Dent.WakeTest.phase_test
#print axioms Dent.WakeTest.isolation
#print axioms Dent.WakeTest.link
#print axioms Dent.WakeTest.history_departure
#print axioms Dent.WakeTest.release_pair
#print axioms Dent.WakeTest.witness
#print axioms Dent.WakeTest.Memory.rebound
#print axioms Dent.WakeTest.Memory.return_load
#print axioms Dent.WakeTest.Memory.finite_launch
#print axioms Dent.WakeTest.Memory.net_out
#print axioms Dent.WakeTest.Memory.renewed
#print axioms Dent.WakeTest.Memory.components
#print axioms Dent.WakeTest.Memory.survives
#print axioms Dent.WakeTest.Memory.regional
#print axioms Dent.WakeTest.Memory.separate
#print axioms Dent.WakeTest.Memory.stage_three
#print axioms Dent.WakeTest.Budget.interference
#print axioms Dent.WakeTest.Budget.recover
#print axioms Dent.WakeTest.Budget.read_eq
#print axioms Dent.WakeTest.Budget.report_eq
#print axioms Dent.WakeTest.Budget.calibration_mismatch
#print axioms Dent.WakeTest.Budget.encode5
#print axioms Dent.WakeTest.Budget.transverse
#print axioms Dent.WakeTest.Budget.total
#print axioms Dent.WakeTest.Budget.report_interval
#print axioms Dent.WakeTest.Budget.exact2
#print axioms Dent.WakeTest.Budget.exact3
#print axioms Dent.WakeTest.Budget.exact4
#print axioms Dent.WakeTest.Budget.reading2
#print axioms Dent.WakeTest.Budget.reading3
#print axioms Dent.WakeTest.Budget.reading4
#print axioms Dent.WakeTest.Budget.stage_four
#print axioms Dent.WakeTest.Budget.no_excess
#print axioms Dent.WakeTest.Scale.live
#print axioms Dent.WakeTest.Scale.live_history
#print axioms Dent.WakeTest.Scale.reference_free
#print axioms Dent.WakeTest.Scale.zero_reference
#print axioms Dent.WakeTest.Scale.mode
#print axioms Dent.WakeTest.Scale.energy_ref
#print axioms Dent.WakeTest.Scale.weak
#print axioms Dent.WakeTest.Scale.spring
#print axioms Dent.WakeTest.Scale.static_factor
#print axioms Dent.WakeTest.Scale.from_records
#print axioms Dent.WakeTest.Scale.comparison
#print axioms Dent.WakeTest.Scale.no_scalar
#print axioms Dent.WakeTest.Scale.twin_free
#print axioms Dent.WakeTest.Scale.no_stream
#print axioms Dent.WakeTest.Scale.indistinguishable
#print axioms Dent.WakeTest.Scale.exact_trace
#print axioms Dent.WakeTest.Scale.measured
#print axioms Dent.WakeTest.Scale.flip
#print axioms Dent.WakeTest.Scale.overlap
#print axioms Dent.WakeTest.Scale.motion
#print axioms Dent.WakeTest.Scale.kinetic_ok
#print axioms Dent.WakeTest.Scale.area_ok
#print axioms Dent.WakeTest.Scale.audit_energy
#print axioms Dent.WakeTest.Scale.direct_term
#print axioms Dent.WakeTest.Scale.material_peak
#print axioms Dent.WakeTest.Scale.no_joint_reading
#print axioms Dent.WakeTest.Scale.no_sustained_excess
#print axioms Dent.WakeTest.Scale.verdict
#print axioms Dent.Rows.lap_wave
#print axioms Dent.Rows.lap_sheet
#print axioms Dent.Rows.force
#print axioms Dent.Rows.reduced
#print axioms Dent.Rows.law
#print axioms Dent.Rows.core
#print axioms Dent.Rows.separate
#print axioms Dent.Rows.common
#print axioms Dent.Rows.same_cut
#print axioms Dent.Rows.same_energy
#print axioms Dent.Rows.same_charge
#print axioms Dent.Rows.current
#print axioms Dent.Rows.certificate
#print axioms Dent.Rows.signal
#print axioms Dent.Rows.step_three
#print axioms Dent.Rows.step_four
#print axioms Dent.Rows.step_five
#print axioms Dent.Rows.margins
#print axioms Dent.Rows.cut
#print axioms Dent.Rows.all_totals
#print axioms Dent.Rows.scaled
#print axioms Dent.Rows.delay
#print axioms Dent.Rows.bracket
#print axioms Dent.Rows.mismatch
#print axioms Dent.Rows.ongoing
#print axioms Dent.Rows.source_flow
#print axioms Dent.Rows.isolated
#print axioms Dent.Rows.axis_clear
#print axioms Dent.Rows.early
#print axioms Dent.Rows.cumulative
#print axioms Dent.Rows.verdict
#print axioms Dent.Rows.observation
#print axioms Dent.Rows.matched_window
#print axioms Dent.Recovery.reduction
#print axioms Dent.Recovery.history_eq
#print axioms Dent.Recovery.free
#print axioms Dent.Recovery.clock_eq
#print axioms Dent.Recovery.cone
#print axioms Dent.Recovery.estimates
#print axioms Dent.Recovery.first_signal
#print axioms Dent.Recovery.sharp
#print axioms Dent.Recovery.single
#print axioms Dent.Recovery.early
#print axioms Dent.Recovery.eventual
#print axioms Dent.Recovery.bounds
#print axioms Dent.Recovery.saturation
#print axioms Dent.Recovery.ceiling
#print axioms Dent.Recovery.band
#print axioms Dent.Recovery.window
#print axioms Dent.Recovery.one_unit
#print axioms Dent.Recovery.tenth_unit
#print axioms Dent.Recovery.unique
#print axioms Dent.Recovery.verdict
#print axioms Dent.Recovery.equal_neighbors
#print axioms Dent.Recovery.domain
#print axioms Dent.Recovery.unaffected
#print axioms Dent.Recovery.external_half
#print axioms Dent.Reload.focus
#print axioms Dent.Reload.released
#print axioms Dent.Reload.restored
#print axioms Dent.Reload.original
#print axioms Dent.Reload.shift
#print axioms Dent.Reload.link
#print axioms Dent.Reload.isolated
#print axioms Dent.Reload.table_ok
#print axioms Dent.Reload.point_ok
#print axioms Dent.Reload.flows
#print axioms Dent.Reload.same_material
#print axioms Dent.Reload.conversion
#print axioms Dent.Reload.observe
#print axioms Dent.Reload.signed_boundary
#print axioms Dent.Reload.memory
#print axioms Dent.Reload.exterior
#print axioms Dent.Reload.carrier_free_at_return
#print axioms Dent.Reload.outside
#print axioms Dent.Reload.repeat_load
#print axioms Dent.Reload.reload
#print axioms Dent.Reload.deepens
#print axioms Dent.Reload.signs
#print axioms Dent.Reload.net
#print axioms Dent.Reload.lowerEnergy
#print axioms Dent.Reload.enough
#print axioms Dent.Reload.split
#print axioms Dent.Reload.undercount
#print axioms Dent.Reload.actual_cost
#print axioms Dent.Reload.clock_history
#print axioms Dent.Reload.continuous
#print axioms Dent.Reload.not_calibrated
#print axioms Dent.Reload.no_joint
#print axioms Dent.Reload.verdict
#print axioms Dent.Dynamic.readout
#print axioms Dent.Dynamic.clocks
#print axioms Dent.Dynamic.endpoint_identity
#print axioms Dent.Dynamic.paid
#print axioms Dent.Dynamic.space
#print axioms Dent.Dynamic.local_balance
#print axioms Dent.WakeTest.Budget.transverse_energy
#print axioms Dent.Dynamic.partition
#print axioms Dent.Dynamic.zero_transfer_of_equal_power
#print axioms Dent.Dynamic.zero_edge_of_zero_material
#print axioms Dent.Dynamic.zero_transfer
#print axioms Dent.Dynamic.zero_edge
#print axioms Dent.Dynamic.support
#print axioms Dent.Dynamic.instant
#print axioms Dent.Dynamic.window
#print axioms Dent.Dynamic.criterion
#print axioms Dent.Dynamic.no_cycle_surplus
#print axioms Dent.Dynamic.drops
#print axioms Dent.Dynamic.speed
#print axioms Dent.Dynamic.no_floor
#print axioms Dent.Dynamic.exact_gap
#print axioms Dent.Dynamic.all_sites
#print axioms Dent.Dynamic.opposite
#print axioms Dent.Dynamic.bound
#print axioms Dent.Dynamic.limits
#print axioms Dent.Dynamic.under
#print axioms Dent.Dynamic.reconstruct
#print axioms Dent.Dynamic.audit
#print axioms Dent.Dynamic.detector
#print axioms Dent.Dynamic.measured
#print axioms Dent.Dynamic.material
#print axioms Dent.Dynamic.shortfall
#print axioms Dent.Dynamic.verdict

-- Regression checks for the two weaker boundary hypotheses from LeanPool #1414.
section
open Dent

-- A sign change preserves power even when the fields differ.
example (A : Finset Site) (f : Dent.Field)
    (a : ∀ i ∈ A, ∀ j, nb i j ∉ A → f i = -f (nb i j)) :
    ∑ i ∈ A, Dynamic.transfer f i = 0 := by
  apply Dynamic.zero_transfer_of_equal_power
  intro i hi j hj
  rw [a i hi j hj]
  simp [wt]

-- The material rows can vanish without requiring a flat substrate.
example (A : Finset Site) (c : Dent.Field) :
    ∑ i ∈ A, Dynamic.edge ⟨fun _ => 0, fun _ => 0, c⟩ i = 0 := by
  apply Dynamic.zero_edge_of_zero_material
  intro i _ j _
  exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end
