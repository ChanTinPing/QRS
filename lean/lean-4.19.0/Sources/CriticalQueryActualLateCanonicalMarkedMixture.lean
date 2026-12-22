module

public import CriticalQueryActualLateUniformMarkedTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1200000 in
/-- Original finite uniform sample FIFO, including the literal old-active
endpoint sets. The only probability input is the comparison of integer
kernels on the actual fine histories (already proved by
terminal_late_joint_tail_to_tv). The exact endpoint part of the bound
introduces no further stochastic input on the host. -/
theorem actual_critical_marked_mixture_tv
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G) (W : ℕ)
    (d : V) (hr : Wh.r≤(univ : Finset V).card) (K U J s depth radius : ℕ)
    (hk : K≤Wh.K) (hDepth0 : 2≤depth) (hDepth : s≤depth) (hRadius : 12*(s+1)≤radius)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hD : 8≤FixedRawHostWindow.mean G) (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤FixedRawHostWindow.mean G/4)
    (q : ℝ) (hq : 0≤q) (hq1 : q≤1)
    (hCal : q=FixedRawHostWindow.mean G/((Fintype.card V:ℝ)-1))
    (hQFit : ((Wh.cap*U:ℕ):ℝ)*q≤1)
    (ε β : ℝ) (hε : 0≤ε) (hβ : 0≤β) (hβ1 : β≤1)
    (hB : ((Wh.cap*U:ℕ):ℝ)*Wh.B/(FixedRawHostWindow.mean G)≤β)
    (hω : FixedRawHostWindow.ω G Wh≤1)
    (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤ε)
    (hMix1 : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1)
    (Ecount Ecal : ℝ)
    (hCnt :
      let L := cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
      let T := initCanonical (univ : Finset V) Wh.r hr
      EventTVBound (pathLaw (orderedLiftKernel G T W L) [] K).mass
        (pathLaw (orderedTrueKernel G T W) [] K).mass Ecount)
    (hCalBad :
      let L := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
      probability (pathLaw L [] K) (fun a=>¬boundedCountCalendar K U J a)≤Ecal) :
    let L := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let T := initCanonical (univ : Finset V) Wh.r hr
    let marks := actualLateMaskMarkSet G W Wh.r 0 0 d
    halfMassL1 (mapLaw (pathLaw (orderedTrueKernel G T W) [] K) (chronologicalMarkedReadout marks K []))
      (join (pathLaw L [] K) (canonicalFullMarkerRef Wh.r K q hq hq1))≤
      Ecount+canonicalFullMarkerBudget G Wh K U J s depth radius q ε β+Ecal := by
  classical
  let L := cappedIntegerReference (W:=W) p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let T := initCanonical (univ : Finset V) Wh.r hr
  let M := fun h=>orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
  let P := pathLaw (orderedTrueKernel G T W) [] K
  let Q := pathLaw (orderedLiftKernel G T W L) [] K
  let R := canonicalFullMarkerRef (W:=W) Wh.r K q hq hq1
  let marks := actualLateMaskMarkSet G W Wh.r 0 0 d
  let η := canonicalFullMarkerBudget G Wh K U J s depth radius q ε β
  have hPQ : halfMassL1 P Q≤Ecount := by
    apply halfMassL1_le_of_EventTV
    intro A
    rw [abs_sub_comm]
    exact hCnt A
  have hη : 0≤η := canonical_full_marker_budget_nonneg G Wh K U J s depth radius q ε β hq hε
  have hMark (a : Path (IntegerAction W) K) (ha : 0<(pathLaw L [] K).mass a)
      (hg : boundedCountCalendar K U J a) :
      halfMassL1 (mapLaw (fixedCountExplicitUpdates M K [] a) (fun z=>
        mapPath Prod.snd K (fixedCountStampedTruth marks K [] a z))) (R a)≤η :=
    actual_canonical_uniform_full_marker_tv G Wh W d hr K U J s depth radius hk hDepth0 hDepth hRadius
      a p hp hp1 ha hg hHalfRoot hHalfChild hD hFresh q hq hq1 hCal hQFit ε β hε hβ hβ1 hB hω hMix hMix1
  have H := actual_marked_calendar_mixture_tv P L M marks [] R (boundedCountCalendar K U J)
    Ecount η hη hPQ hMark
  change halfMassL1 (mapLaw P (chronologicalMarkedReadout marks K []))
    (join (pathLaw L [] K) R)≤Ecount+η+Ecal
  exact H.trans (add_le_add_right hCalBad _)

#print axioms actual_critical_marked_mixture_tv
end
end JSP960.CriticalQuery.FixedSample

