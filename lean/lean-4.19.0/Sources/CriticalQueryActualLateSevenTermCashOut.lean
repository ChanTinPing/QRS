module

public import CriticalQueryActualLateSevenTermBillBreakdown
public import CriticalQueryActualLateProcessedScore
public import CriticalQueryActualLatePhysicalNoise
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem late_along_of_all_prefixes {W : ℕ}
    (P : List (IntegerAction W×OrderedArrival W V)→Prop) (n : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hP : ∀ m : Fin n,P (finalHistory m.val h (takeTape n m.val m.isLt.le w))) :
    alongLateLift P n h w := by
  induction n generalizing h with
  | zero => exact True.intro
  | succ n ih =>
    refine ⟨hP 0,?_⟩
    apply ih
    intro m
    exact hP m.succ

omit [Fintype V] [DecidableEq V] in
theorem late_costSum_prefix_upper {W : ℕ}
    (q u v o : List (IntegerAction W×OrderedArrival W V)→ℝ) (a b : ℝ)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hGood : alongLateLift (fun h=>q h≤u h+o h+a*v h+b) n h w) :
    costSum q (finalHistory n h w)-costSum q h≤
      (costSum u (finalHistory n h w)-costSum u h)+
        (costSum o (finalHistory n h w)-costSum o h)+
        a*(costSum v (finalHistory n h w)-costSum v h)+(n:ℝ)*b := by
  induction n generalizing h with
  | zero => simp [finalHistory]
  | succ n ih =>
    have hT := ih (w.1::h) w.2 hGood.2
    simp only [costSum] at hT
    have hS := hGood.1
    change q h≤u h+o h+a*v h+b at hS
    simp only [finalHistory,Nat.cast_succ]
    linarith only [hT,hS]

omit [DecidableEq V] in
theorem absolute_degree_score_le_sqrt_moment
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) (D K F : ℝ)
    (hK : (P.card:ℝ)≤K) (hF : (∑ x∈P,(degreeReal G x-D)^2)≤F) :
    scoreSum (fun x=>|degreeReal G x-D|) P≤√(K*F) := by
  have hP : 0≤(P.card:ℝ) := by positivity
  have hF0 : 0≤(∑ x∈P,(degreeReal G x-D)^2) := sum_nonneg (fun _ _=>sq_nonneg _)
  have hSQ := sum_mul_sq_le_sq_mul_sq P (fun _=>(1:ℝ)) (fun x=>|degreeReal G x-D|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hSQ
  have hS : 0≤scoreSum (fun x=>|degreeReal G x-D|) P := sum_nonneg (fun _ _=>abs_nonneg _)
  exact (Real.le_sqrt hS (mul_nonneg (hP.trans hK) (hF0.trans hF))).2
    (hSQ.trans (mul_le_mul hK hF hF0 (hP.trans hK)))

set_option maxHeartbeats 900000 in
theorem actual_late_path_square_debt_cash_out
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (hW : Wh.cap≤W+2) (hC : 0<Wh.cap)
    (D t b e : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D) (ht : 0≤t) (hb : 0≤b) (he : 0≤e)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (φ : V→ℝ) (s : ℕ)
    (hPot : ∀ x y,|finitePotential G ((Wh.r:ℝ)/Fintype.card V) (codegreeResidual G φ x) s y|≤b)
    (hRem : ∀ x y,|(hostStep G ((Wh.r:ℝ)/Fintype.card V))^[s] (codegreeResidual G φ x) y|≤e)
    (A : ℝ) (hA : ∀ y,|coeff (fun x=>codegreeOff G x y) φ|≤A)
    (K : ℕ) (hK : K≤Wh.K) (w : Path (IntegerAction W×OrderedArrival W V) K)
    (hw : 0<(pathLaw (orderedLiftKernel G (initCanonical univ Wh.r hr) W
        (cappedIntegerReference (D/((Fintype.card V:ℝ)-1)) hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) [] K).mass w)
    (F C L Q J Z O : ℝ)
    (hF : liftedGoodHostScore (fun x=>(degreeReal G x-D)^2) W K Wh.cap d w≤F)
    (hPhi : liftedGoodHostScore (fun x=>(φ x-1)^2) W K Wh.cap d w≤C)
    (hCoef : liftedGoodHostScore (fun y=>(coeff (fun x=>codegreeOff G x y) φ-D^2/(Fintype.card V:ℝ))^2)
        W K Wh.cap d w≤L)
    (hOld : costSum (physicalOldLocalSquare G (initCanonical univ Wh.r hr) W) (finalHistory K [] w)≤O)
    (hWidths : ∀ m : Fin (K+1),
      let S := orderedFineCursor G (initCanonical univ Wh.r hr) W
        (finalHistory m.val [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w))
      ((active S.state.queue).length:ℝ)≤Q ∧ (S.state.roots.card:ℝ)≤J)
    (hNoise : ∀ (y : V) (m : Fin (K+1)),
      let T := initCanonical univ Wh.r hr
      let p := D/((Fintype.card V:ℝ)-1)
      let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
        cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
      let g := finitePotential G ((Wh.r:ℝ)/Fintype.card V) (codegreeResidual G φ y) s
      haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
      |score (orderedGuardedPhysicalScore G T W g L (literalLateLiftGuard G Wh T W d))
        (fun _=>true) m.val 0 [] (takeTape K m.val (Nat.le_of_lt_succ m.isLt) w)|≤Z) :
    let n : ℝ := Fintype.card V
    let p := D/(n-1)
    let p0 := (Wh.r:ℝ)/n
    let T := initCanonical univ Wh.r hr
    let E := actualLateFixedPredictableError n D t Wh.r Wh.K Wh.cap Wh.B
    let U := Z+b*Q+(b*E+e)*(Wh.K:ℝ)+b*p0*√((Wh.K:ℝ)*F)+b*J
    costSum (fun h=>literalLateRowSquareDebt G D (orderedFineCursor G T W h)) (finalHistory K [] w)≤
      F+O+3*(Wh.K:ℝ)^2*L+(K:ℝ)*latePhysicalSquareCommon p D n Wh.K Wh.B J A F C U := by
  classical
  let n : ℝ := Fintype.card V
  let p := D/(n-1)
  let p0 := (Wh.r:ℝ)/n
  let T := initCanonical univ Wh.r hr
  let R : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let E := actualLateFixedPredictableError n D t Wh.r Wh.K Wh.cap Wh.B
  let U := Z+b*Q+(b*E+e)*(Wh.K:ℝ)+b*p0*√((Wh.K:ℝ)*F)+b*J
  let C0 := latePhysicalSquareCommon p D n Wh.K Wh.B J A F C U
  let CC := fun h=>literalLateRowSquareDebt G D (orderedFineCursor G T W h)
  let F0 := actualLatePopHostScore G T W (fun x=>(degreeReal G x-D)^2)
  let O0 := physicalOldLocalSquare G T W
  let L0 := actualLatePopHostScore G T W (fun y=>(coeff (fun x=>codegreeOff G x y) φ-D^2/n)^2)
  have hE : 0≤E := by
    unfold E actualLateFixedPredictableError
    have hp' : 0≤p := hp.le
    have hd' : 0<n-1 := by linarith
    positivity
  have hBase := actual_literal_late_initial_invariant G Wh W d hr
  have hAll : alongLateLift (fun h=>CC h≤F0 h+O0 h+3*(Wh.K:ℝ)^2*L0 h+C0) K [] w := by
    apply late_along_of_all_prefixes
    intro m
    let i : Fin (K+1) := ⟨m.val,m.isLt.trans (Nat.lt_succ_self _)⟩
    let v := takeTape K m.val m.isLt.le w
    let h := finalHistory m.val [] v
    let S := orderedFineCursor G T W h
    have hv := actual_late_takeTape_positive (orderedLiftKernel G T W R) K m.val m.isLt.le [] w hw
    have hhLen : h.length≤Wh.K := by
      simp only [h,length_finalHistory_ordinal,List.length_nil,zero_add]
      exact m.isLt.le.trans hK
    have hh : ([] : List (IntegerAction W×OrderedArrival W V)).length+m.val≤Wh.K := by
      simpa using m.isLt.le.trans hK
    have hi := (actual_literal_late_physical_invariant_on_support G Wh T W d p hp hp1 m.val [] v hBase hh hv).2
    have hd := actual_late_processed_prefix_score_le_host_score G Wh W d hr p hp hp1 K m.val
      m.isLt.le hK w hw (fun x=>(degreeReal G x-D)^2) (fun _=>sq_nonneg _)
    have hPhi' := actual_late_processed_prefix_score_le_host_score G Wh W d hr p hp hp1 K m.val
      m.isLt.le hK w hw (fun x=>(φ x-1)^2) (fun _=>sq_nonneg _)
    have hJ := (hWidths i).2
    have hQ := (hWidths i).1
    have hF' : (∑ x∈S.state.processed,(degreeReal G x-D)^2)≤F := hd.trans hF
    have hC' : (∑ x∈S.state.processed,(φ x-1)^2)≤C := hPhi'.trans hPhi
    have hPopN : (S.state.processed.card:ℝ)≤(Wh.K:ℝ) := by
      change ((orderedFineCursor G T W h).state.processed.card:ℝ)≤(Wh.K:ℝ)
      exact_mod_cast hi.1.proc.trans hhLen
    have hsqrt := absolute_degree_score_le_sqrt_moment G S.state.processed D (Wh.K:ℝ) F hPopN hF'
    have hU (y : V) : |scoreSum (codegreeResidual G φ y) S.state.processed|≤U := by
      have hTally := actual_late_signed_processed_potential_budget G Wh W d hr hW hC D t b e hN hD ht hb
        hp hp1 (codegreeResidual G φ y) s (hPot y) (hRem y) m.val v (m.isLt.le.trans hK) hv
      apply hTally.trans
      dsimp only
      unfold literalLateDebt
      have h1 := hNoise y i
      have h2 := mul_le_mul_of_nonneg_left hQ hb
      have h3 := mul_le_mul_of_nonneg_left hPopN (add_nonneg (mul_nonneg hb hE) he)
      have h4 := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0≤b*p0)
      have h5 := mul_le_mul_of_nonneg_left hJ hb
      dsimp only at h1 h2 h5
      change _≤U
      unfold U
      linarith only [h1,h2,h3,h4,h5]
    exact actual_late_seven_term_row_breakdown G Wh T W d D φ J A F C U h hi.1 hhLen hJ hF' hC' hU hA
  have hDebt := late_costSum_prefix_upper CC F0 L0 O0 (3*(Wh.K:ℝ)^2) C0 K [] w hAll
  simp only [costSum,sub_zero] at hDebt
  have hDF := (actual_late_total_pop_debt_le_host_score G Wh W d hr _ (fun _=>sq_nonneg _) p hp hp1 K w hK hw).trans hF
  have hDL := (actual_late_total_pop_debt_le_host_score G Wh W d hr _ (fun _=>sq_nonneg _) p hp hp1 K w hK hw).trans hCoef
  change costSum F0 (finalHistory K [] w)≤F at hDF
  change costSum L0 (finalHistory K [] w)≤L at hDL
  change costSum O0 (finalHistory K [] w)≤O at hOld
  exact hDebt.trans (by
    change costSum F0 (finalHistory K [] w)+costSum O0 (finalHistory K [] w)+
      3*(Wh.K:ℝ)^2*costSum L0 (finalHistory K [] w)+(K:ℝ)*C0≤F+O+3*(Wh.K:ℝ)^2*L+(K:ℝ)*C0
    linarith only [hDF,hOld,mul_le_mul_of_nonneg_left hDL (by positivity : 0≤3*(Wh.K:ℝ)^2)])

#print axioms actual_late_path_square_debt_cash_out
end
end JSP960.CriticalQuery.FixedSample
