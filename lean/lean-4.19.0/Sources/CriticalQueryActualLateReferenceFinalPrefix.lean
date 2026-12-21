module

public import CriticalQueryActualLateReferenceExactVeto
public import CriticalQueryActualLateReferenceUncap
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def criticalCappedMarkedReference {W : ℕ} (r cap K : ℕ) (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    FiniteLaw (Path (IntegerAction W) K×Path (Finset (Fin (W+3)×Fin r)) K) :=
  join (pathLaw (cappedIntegerReference q hq hq1 cap (literalReferenceRemaining r)) [] K)
    (canonicalFullMarkerRef r K q hq.le hq1.le)

def exactGraphVetoBudget (r K : ℕ) (q : ℝ) : ℝ :=
  let c := (1-q^3)^r.choose 3
  let E := (r.choose 3:ℝ)*(3*(r:ℝ))*(q^5+q^6)
  let D := q^3*((K:ℝ)*(1+r*q))*(r.choose 2:ℝ)
  D/(c-E)+(E+D)/(c-(E+D))

theorem literal_TF_graph_tape_vs_reference_capped
    (R : Finset V) (W K cap : ℕ) (hW : R.card≤W+2) (hK : K≤R.card)
    (d : V) (q : ℝ) (hq : 0<q) (hq1 : q<1) (t : ℝ) (ht : 0≤t)
    (hV :
      let c := (1-q^3)^R.card.choose 3
      let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
      let D := q^3*((K:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
      E+D<c) :
    let p := bitField (E:=Finset V) q hq.le hq1.le
    let T := fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K d x)
    EventTVBound (pushMass T (tiltedMass p (vetoWeight (erTriangleFree R))))
      (criticalCappedMarkedReference R.card cap K q hq hq1).mass
      (exactGraphVetoBudget R.card K q+(K:ℝ)*Real.exp ((R.card:ℝ)*q*(Real.exp t-1)-t*cap)) := by
  classical
  let p := bitField (E:=Finset V) q hq.le hq1.le
  let T := fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K d x)
  let A := pathLaw (referenceIntegerKernel (W:=W) q hq.le hq1.le (literalReferenceRemaining R.card)) [] K
  let B := pathLaw (cappedIntegerReference (W:=W) q hq hq1 cap (literalReferenceRemaining R.card)) [] K
  let C := canonicalFullMarkerRef (W:=W) R.card K q hq.le hq1.le
  have hAB : halfMassL1 A B≤(K:ℝ)*Real.exp ((R.card:ℝ)*q*(Real.exp t-1)-t*cap) :=
    reference_uncapped_to_capped_counts_tv R.card cap K q t hq hq1 ht
  have hJoin : halfMassL1 (join A C) (join B C)≤(K:ℝ)*Real.exp ((R.card:ℝ)*q*(Real.exp t-1)-t*cap) := by
    apply (halfMassL1_join _ _ _ _).trans
    have h0 : pathMean A (fun a=>halfMassL1 (C a) (C a))=0 := by simp [pathMean,halfMassL1]
    rw [h0,add_zero]
    exact hAB
  have hMark := reference_graph_uncapped_exact_marked_path R W K hW hK d q hq hq1
  have hVeto := reference_exact_graph_readout_veto_cost R W K hW hK d q hq hq1 hV
  change EventTVBound (pushMass T _) (mapLaw p T).mass (exactGraphVetoBudget R.card K q) at hVeto
  change mapLaw p T=join A C at hMark
  rw [hMark] at hVeto
  exact eventTVBound_triangle hVeto (fun S=>(eventTV_of_halfMassL1 (join A C) (join B C) S).trans hJoin)

#print axioms literal_TF_graph_tape_vs_reference_capped
end
end JSP960.CriticalQuery.FixedSample

