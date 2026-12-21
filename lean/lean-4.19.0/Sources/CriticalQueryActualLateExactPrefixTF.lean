module

public import CriticalQueryActualLateReferenceFinalPrefix
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]

abbrev CriticalExactPrefixTape (W K r : ℕ) :=
  Path (IntegerAction W) K×Path (Finset (Fin (W+3)×Fin r)) K

def criticalExactPrefixCast (W K : ℕ) {r s : ℕ} (h : r=s) :
    CriticalExactPrefixTape W K r→CriticalExactPrefixTape W K s := fun x=>h ▸ x

omit [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z] in
theorem criticalCappedMarkedReference_card_cast (W K cap r s : ℕ) (h : r=s)
    (q : ℝ) (hq : 0<q) (hq1 : q<1) :
    mapLaw (criticalCappedMarkedReference (W:=W) r cap K q hq hq1) (criticalExactPrefixCast W K h)=
      criticalCappedMarkedReference (W:=W) s cap K q hq hq1 := by
  subst s
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  rfl

set_option maxHeartbeats 1600000 in
/-- A real host's entire visible count + exact old-active endpoint prefix
compared directly with the prefix of a genuine ER graph conditioned on
triangle-freeness, not with an oracle inferred from only one-step
marginals. The reference graph may use any original roster with size r. -/
theorem actual_critical_exact_prefix_vs_TF
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (K U J s depth radius : ℕ)
    (hk : K≤Wh.K) (hDepth0 : 2≤depth) (hDepth : s≤depth) (hRadius : 12*(s+1)≤radius)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hD : 8≤FixedRawHostWindow.mean G) (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
    (q : ℝ) (hq : 0<q) (hq1 : q<1)
    (hCal : q=FixedRawHostWindow.mean G/((Fintype.card V:ℝ)-1))
    (hQFit : ((Wh.cap*U:ℕ):ℝ)*q≤1)
    (ε β : ℝ) (hε : 0≤ε) (hβ : 0≤β) (hβ1 : β≤1)
    (hB : ((Wh.cap*U:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε)
    (hMix1 : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1)
    (Ecount Ecal : ℝ)
    (hCnt :
      let L := cappedIntegerReference q hq hq1 Wh.cap (literalReferenceRemaining Wh.r)
      let T := initCanonical (univ : Finset V) Wh.r hr
      EventTVBound (pathLaw (orderedLiftKernel G T W L) [] K).mass
        (pathLaw (orderedTrueKernel G T W) [] K).mass Ecount)
    (hCalBad :
      let L := cappedIntegerReference (W:=W) q hq hq1 Wh.cap (literalReferenceRemaining Wh.r)
      probability (pathLaw L [] K) (fun a=>¬boundedCountCalendar K U J a)≤Ecal)
    (R : Finset Z) (dR : Z) (hR : R.card=Wh.r) (hWR : R.card≤W+2) (hKR : K≤R.card)
    (t : ℝ) (ht : 0≤t)
    (hV :
      let c := (1-q^3)^R.card.choose 3
      let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
      let D := q^3*((K:ℝ)*(1+R.card*q))*(R.card.choose 2:ℝ)
      E+D<c) :
    let P := bitField (E:=Finset Z) q hq.le hq1.le
    let f := fun x=>(refMacroCountPath R W K x,refMacroExactMarkPath R W K dR x)
    let T := initCanonical (univ : Finset V) Wh.r hr
    let marks := actualLateMaskMarkSet G W Wh.r 0 0 d
    let Ptrue := mapLaw (pathLaw (orderedTrueKernel G T W) [] K) (chronologicalMarkedReadout marks K [])
    EventTVBound Ptrue.mass (pushMass (criticalExactPrefixCast W K hR)
        (pushMass f (tiltedMass P (vetoWeight (erTriangleFree R)))))
      (Ecount+canonicalFullMarkerBudget G Wh K U J s depth radius q ε β+Ecal+
        (exactGraphVetoBudget R.card K q+(K:ℝ)*Real.exp ((R.card:ℝ)*q*(Real.exp t-1)-t*Wh.cap))) := by
  classical
  let C := criticalCappedMarkedReference (W:=W) Wh.r Wh.cap K q hq hq1
  let C' := criticalCappedMarkedReference (W:=W) R.card Wh.cap K q hq hq1
  have hA := actual_critical_marked_mixture_tv G Wh W d hr K U J s depth radius hk hDepth0 hDepth hRadius
    q hq hq1 hHalfRoot hHalfChild hD hFresh q hq.le hq1.le hCal hQFit ε β hε hβ hβ1 hB hω hMix hMix1 Ecount Ecal hCnt hCalBad
  have hT := literal_TF_graph_tape_vs_reference_capped R W K Wh.cap hWR hKR dR q hq hq1 t ht hV
  have hB := eventTVBound_pushMass hT (criticalExactPrefixCast W K hR)
  have hE := criticalCappedMarkedReference_card_cast W K Wh.cap R.card Wh.r hR q hq hq1
  change mapLaw C' (criticalExactPrefixCast W K hR)=C at hE
  change EventTVBound _ (mapLaw C' (criticalExactPrefixCast W K hR)).mass _ at hB
  rw [hE] at hB
  apply eventTVBound_triangle (fun S=>(eventTV_of_halfMassL1 _ C S).trans hA)
  intro S
  rw [abs_sub_comm]
  exact hB S

#print axioms actual_critical_exact_prefix_vs_TF
end
end JSP960.CriticalQuery.FixedSample

