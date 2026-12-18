import DentDirection
import DentHeading
import DentSubsequent
import DentDelays
import CenterDelays
import RegionalCheck
import RegionalSurplus

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let expected := ["DentBridge", "DentMomentum", "DentForce", "DentProbe",
    "DentSignal", "DentResult", "DentSign",
    "DentFront", "DentLag", "DentGain", "DentDecay", "DentEcho", "DentPlane", "DentSymmetry", "DentControl", "DentDirection", "DentCone", "DentHeading",
    "DentWake", "DentStorage", "DentTrain", "DentTag", "DentPairField", "DentRead", "DentDensity", "DentBalance", "DentReference", "DentSubsequent",
    "DentFlight", "DentArrival", "DentTransit", "DentRim", "DentRay", "DentOpticalScale", "DentCertificate", "DentSigns", "DentDelayRead", "DentClear", "DentWindow", "DentDelays",
    "CenterRows", "CenterLift", "CenterOptics", "CenterRead", "CenterTransfer", "CenterDepth", "CenterWindow", "CenterContrast", "CenterDelays",
    "RegionalCheck", "RegionalEnergy", "RegionalForward", "RegionalSurplus"]
  for m in expected ++ ["LeanDarkMatterDerivation.CompactMeter", "LeanDarkMatterDerivation.CostScale",
      "LeanDarkMatterDerivation.DynamicObserver", "LeanDarkMatterDerivation.Persistence",
      "LeanDarkMatterDerivation.SpatialScale", "LeanDarkMatterDerivation.Signal", "LightDeflection.BrightPlane", "LightDeflection.GlobalImpulse", "LightDeflection.CarrierEnergy",
      "LeanDarkMatterDerivation.DynamicPulse", "LeanMaxwellDerivation.Carrier"] do
    unless env.header.moduleNames.any (fun n => n.toString == m) do
      throwError "missing module {m}"
  for h : k in *...env.header.moduleNames.size do
    let m := env.header.moduleNames[k]
    if expected.contains m.toString then
      let data := env.header.moduleData[k]!
      for n in data.constNames do
        let some _ := env.find? n | throwError "missing declaration {n}"
        for ax in ← Lean.collectAxioms n do
          unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
            throwError "unexpected axiom {ax} in {n}"
      logInfo m!"V3_AUDITED_MODULE {m}"
  logInfo "V3_ENVIRONMENT_AUDIT_PASS"

#print axioms DentOptics.opticalWitness
#print axioms DentOptics.impulseBounds
#print axioms DentOptics.ordinary
#print axioms DentOptics.noSpring
#print axioms DentOptics.witness
#print axioms DentOptics.towardIff
#print axioms DentOptics.reversal
#print axioms DentOptics.persistenceBand
#print axioms DentOptics.brightPersists
#print axioms DentOptics.actualReading
#print axioms DentOptics.noFrontAngle
#print axioms DentOptics.paired
#print axioms DentOptics.wakeLaw
#print axioms DentOptics.secondLaw
#print axioms DentOptics.twoSignals
#print axioms DentOptics.Delay.clearedIff
#print axioms DentOptics.Delay.threeDelays
#print axioms DentOptics.Delay.clearedVisit
#print axioms DentOptics.Delay.Center.checkedSteps
#print axioms DentOptics.Delay.Center.certifiedHistory
#print axioms DentOptics.Delay.Center.centralDelays
#print axioms DentOptics.Delay.Center.decomposed
#print axioms DentOptics.Delay.Center.control
#print axioms DarkMatterReview.regionalSurplus
#print axioms DarkMatterReview.combinedSurplus
#print axioms DarkMatterReview.observer
#print axioms DarkMatterReview.challenge
#print axioms DarkMatterReview.sameProjection
#check Dent.Spatial.observes
#check LightDeflection.Dynamic.Flyby.atDepth

-- Provider entry points needed to keep the downstream proof reproducible.
#check Dent.Dynamic.response
#check Dent.Dynamic.working
#check LeanEinstein.Wave.native_wave
#check LeanEinstein.Wave.phase_derivative
#check LeanEinstein.Stage2.nativeEnergy
#check LightDeflection.Dynamic.free
#check LightDeflection.Dynamic.Flyby.Carrier.kickSplit
#check LightDeflection.Dynamic.Flyby.Modes.shearInside
#check LightDeflection.Dynamic.Flyby.Modes.springBracket
#check LightDeflection.Dynamic.Flyby.Modes.projection
