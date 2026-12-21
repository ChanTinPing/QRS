module

public import CriticalQueryActualLateNativeCyclicPGWCountMass
public import CriticalQueryActualLateNativeCyclicCanvasBridge
@[expose] public section

/-! Shared finite labelled PGW reference. The explicit failure value avoids
mixing truncated forests with the genuinely empty cyclic footprint. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

def nativeCyclicCanonicalSeedPairs (offset : ℕ) : List ℕ→Finset (ℕ×ℕ)
  | []=>∅
  | l::ls=>
    (range l).biUnion (fun j=>
      {(offset+j,offset+(j+1)%l),(offset+(j+1)%l,offset+j)}) ∪
      nativeCyclicCanonicalSeedPairs (offset+l) ls

def nativeCyclicLengthIntensity (μ : ℝ) {L : ℕ} (l : Fin L) :=
  μ^(l.val+4)/(2*(l.val+4:ℕ):ℝ)

theorem native_cyclic_length_intensity_nonneg (μ : ℝ) (hμ : 0≤μ) {L : ℕ} (l : Fin L) :
    0≤nativeCyclicLengthIntensity μ l := by unfold nativeCyclicLengthIntensity; positivity

def nativeCyclicCanonicalCountLaw (r L : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    FiniteLaw (Fin L→Option (Fin r)) :=
  piLaw (fun l=>window (nativeCyclicLengthIntensity μ l)
    (native_cyclic_length_intensity_nonneg μ hμ l) r)

def nativeCyclicCanonicalSeedList {r L : ℕ} (w : Fin L→Option (Fin r)) : List ℕ :=
  (List.ofFn (fun i : Fin L=>List.replicate (w i |>.map Fin.val |>.getD 0) (i.val+4))).flatten

def nativeCyclicCanonicalSeedLegal {r L : ℕ} (w : Fin L→Option (Fin r)) (T : ℕ) : Prop :=
  (∀ l,w l≠none) ∧ (nativeCyclicCanonicalSeedList w).sum≤r ∧ (nativeCyclicCanonicalSeedList w).sum≤T

def nativeCyclicCanonicalForestLegal (r W T s : ℕ) (w : Path (Option (Fin (W+3))) T) : Prop :=
  let D := forestPlantedOrdinalFromTape s W T w
  nativePgwLiteralTapeGood s W [] T w ∧ D.processed=D.known ∧ D.known≤r ∧ D.known≤T

def nativeCyclicCanvasOptionKey {r : ℕ} (x : NativeQueryCanvas r) :
    Option (NativeLabelledCycleBlock r) := x.map (fun y=>nativeCycleKeyFromPairs r y.2)

def nativeCyclicCanonicalPgwWithFailure (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    FiniteLaw (Option (NativeLabelledCycleBlock r)) :=
  applyFiniteRandomKernel (nativeCyclicCanonicalCountLaw r L μ hμ) (fun u=>
    let ls := nativeCyclicCanonicalSeedList u
    let s := ls.sum
    if nativeCyclicCanonicalSeedLegal u T then
      applyFiniteRandomKernel (pathLaw (forestPlantedVisibleKernel s W μ hμ) [] T) (fun w=>
        if nativeCyclicCanonicalForestLegal r W T s w then
          mapLaw (forestPlantedCoreCanvasRelabel (forestPlantedCoreCanvas r W T
            (nativeCyclicCanonicalSeedPairs 0 ls) s w)) nativeCyclicCanvasOptionKey
        else dummy none)
    else dummy none)

def nativeCyclicCanonicalPgw (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    FiniteLaw (NativeLabelledCycleBlock r) :=
  mapLaw (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ)
    (fun x=>x.getD (nativeCycleKeyFromPairs r ∅))

theorem native_cyclic_canvas_option_success {r : ℕ} (x : NativeQueryCanvas r) (hx : x≠none) :
    nativeCyclicCanvasOptionKey x=some (nativeCyclicKeyOfCanvas x) := by
  cases x with
  | none => contradiction
  | some => rfl

#print axioms native_cyclic_canvas_option_success
end
end JSP960.CriticalQuery.FixedSample

