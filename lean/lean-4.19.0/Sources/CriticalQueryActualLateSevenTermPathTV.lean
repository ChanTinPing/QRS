module

public import CriticalQueryActualLateSevenTermHellinger
public import CriticalQueryActualLateTallyTelescope
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem actual_late_along_cost_additive
    (W : ℕ) (g B : List (IntegerAction W×OrderedArrival W V)→ℝ) (u v : ℝ)
    (P : List (IntegerAction W×OrderedArrival W V)→Prop)
    (hB : ∀ h,P h→B h=u+v*g h)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n) (hP : alongLateLift P n h w) :
    costSum B (finalHistory n h w)-costSum B h=
      (n:ℝ)*u+v*(costSum g (finalHistory n h w)-costSum g h) := by
  induction n generalizing h with
  | zero => simp [finalHistory]
  | succ n ih =>
    have hS := ih (w.1::h) w.2 hP.2
    have hNow := hB h hP.1
    simp only [costSum] at hS
    simp only [finalHistory,Nat.cast_succ]
    linarith only [hS,hNow,congrArg (fun z : ℝ=>v*z) hNow]

/-- The true labelled *ordered prefix* is close to a common lifted count
law whenever its seven-term physical cost is small in probability.
Every exceptional history is charged only through the reverse-path
stopping inequality. -/
theorem actual_late_tv_from_physical_square_debt
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card) (hW : Wh.Δ≤W+2)
    (D a t : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (hA : 0<a) (ht : 0≤t)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (hRD : a≤(Wh.r:ℝ)*D/(8*(Fintype.card V:ℝ))) (hDeg : ∀ x,D/2≤degreeReal G x)
    (hFresh : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤D/4)
    (hQuota : 2*(Wh.K*(Wh.cap+1))≤Wh.r)
    (hHalf : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V) (hQuarter : 4*Wh.Δ≤Fintype.card V)
    (K : ℕ) (hK : K≤Wh.K) (e : ℝ) (he : 0≤e) :
    let n : ℝ := Fintype.card V
    let p := D/(n-1)
    let T := initCanonical univ Wh.r hr
    let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
      cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    let P := pathLaw (orderedLiftKernel G T W L) [] K
    let u := literalLateRowDeterministicBase n D Wh.r Wh.Δ Wh.cap t
    let v := 14*(2*(Wh.r:ℝ)/n)^2/a
    let B := fun h=>literalLateRowSquareDebt G D (orderedFineCursor G T W h)
    EventTVBound P.mass (pathLaw (orderedTrueKernel G T W) [] K).mass
      (probability P (fun w=>e<(K:ℝ)*u+v*costSum B (finalHistory K [] w))+√e) := by
  classical
  let n : ℝ := Fintype.card V
  let p := D/(n-1)
  let T := initCanonical univ Wh.r hr
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let LK := orderedLiftKernel G T W L
  let P := pathLaw LK [] K
  let u := literalLateRowDeterministicBase n D Wh.r Wh.Δ Wh.cap t
  let v := 14*(2*(Wh.r:ℝ)/n)^2/a
  let B := fun h=>literalLateRowSquareDebt G D (orderedFineCursor G T W h)
  let good := fun h : List (IntegerAction W×OrderedArrival W V)=>
    h.length<Wh.K ∧ literalLatePhysicalInvariant G Wh T W d h
  let B' := fun h=>if good h then u+v*B h else 2
  have hLoc (h : List (IntegerAction W×OrderedArrival W V)) :
      hsq (orderedTrueKernel G T W h) (LK h)≤B' h := by
    by_cases hh : good h
    · have hh' : h.length<Wh.K ∧ literalLatePhysicalInvariant G Wh T W d h := hh
      simpa only [B',ite_eq_left hh] using literal_late_actual_hsq_from_seven_term_row G Wh T W d hW
        D a t hN hD hA ht hp hp1 hRD hDeg hFresh hQuota hHalf hQuarter h hh'.2 hh'.1
    · simpa only [B',ite_eq_right hh] using hsq_le_two_any (orderedTrueKernel G T W h) (LK h)
  have H := tv_from_reverse_path_upper_bill (orderedTrueKernel G T W) LK B' hLoc K e he
  have hPG (w : Path (IntegerAction W×OrderedArrival W V) K) (hw : 0<P.mass w) :
      alongLateLift good K [] w := by
    have hi := actual_literal_late_initial_invariant G Wh W d hr
    have hLen : ([] : List (IntegerAction W×OrderedArrival W V)).length+K≤Wh.K := by simpa using hK
    have hA' := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 K [] w hi hLen hw).1
    have hMono : ∀ (x : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) (z : Path
        (IntegerAction W×OrderedArrival W V) x),
        alongLateLift (fun j=>literalLateLiftGuard G Wh T W d j ∧
          ordinalQueueSuffix (ordinalFromCounts (j.map Prod.fst)) (ordinalPopCount (j.map Prod.fst)) ∧
          physicalProcessedOrdinals G T W j) x h z → alongLateLift good x h z := by
      intro x
      induction x with
      | zero => exact fun _ _ _=>True.intro
      | succ i ih =>
        intro h z hx
        exact ⟨⟨hx.1.1.1,hx.1.1.2.1,hx.1.1.2.2,hx.1.2⟩,ih _ _ hx.2⟩
    exact hMono K [] w hA'
  have hEq : probability P (fun w=>e<costSum B' (finalHistory K [] w))=
      probability P (fun w=>e<(K:ℝ)*u+v*costSum B (finalHistory K [] w)) := by
    unfold probability
    apply sum_congr rfl
    intro w _
    by_cases hw : 0<P.mass w
    · have hB (h : List (IntegerAction W×OrderedArrival W V)) (hh : good h) : B' h=u+v*B h := ite_eq_left hh
      have heq := actual_late_along_cost_additive W B B' u v good hB K [] w (hPG w hw)
      simp only [costSum,sub_zero] at heq
      dsimp only
      simp only [heq]
    · have hz := le_antisymm (le_of_not_gt hw) (P.nonneg w)
      simp [hz]
  change EventTVBound P.mass (pathLaw (orderedTrueKernel G T W) [] K).mass
    (probability P (fun w=>e<(K:ℝ)*u+v*costSum B (finalHistory K [] w))+√e)
  change EventTVBound P.mass (pathLaw (orderedTrueKernel G T W) [] K).mass
    (probability P (fun w=>e<costSum B' (finalHistory K [] w))+√e) at H
  rwa [hEq] at H

#print axioms actual_late_tv_from_physical_square_debt
end
end JSP960.CriticalQuery.FixedSample
