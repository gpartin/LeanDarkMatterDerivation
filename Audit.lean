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
