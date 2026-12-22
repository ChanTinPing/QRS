module

public import TrueFourCycleLongInjectiveNativeMiddleRoot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Interval
noncomputable section

def longInjectiveMiddleLogCut (n : ℕ) (K : ℝ) : ℕ :=
  ⌈((36*Real.exp 2+K)/Real.log 2)*Real.log (n:ℝ)⌉₊

theorem longInjective_middle_log_tail_numeric (n : ℕ) (hn : 3≤n) (h K : ℝ)
    (hh : 1≤h) (hhN : h≤(n:ℝ)) :
    (1/2:ℝ)^longInjectiveMiddleLogCut n K*
      Real.exp (36*Real.exp 2*degreeGateNormHorizon h)≤(n:ℝ)^(-K) := by
  let x := (n:ℝ)
  let J := longInjectiveMiddleLogCut n K
  let C := 36*Real.exp 2
  have hx3 : 3≤x := by unfold x; exact_mod_cast hn
  have hx : 0<x := by linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hJ := Nat.le_ceil (((C+K)/Real.log 2)*Real.log x)
  have hThresh : (C+K)*Real.log x≤(J:ℝ)*Real.log 2 := by
    calc
      _ = (((C+K)/Real.log 2)*Real.log x)*Real.log 2 := by field_simp [hlog2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ hlog2.le
  have hSpan : degreeGateNormHorizon h≤Real.log x := by
    have H := Real.log_le_log (show 0<1+2*h by linarith)
      (show 1+2*h≤x^2 by nlinarith [mul_nonneg (show 0≤x by positivity) (show 0≤x-3 by linarith)])
    rw [Real.log_pow] at H
    norm_num at H
    unfold degreeGateNormHorizon
    linarith only [H]
  have hHalf : (1/2:ℝ)^J=Real.exp (-(J:ℝ)*Real.log 2) := by
    have he : Real.exp (-Real.log 2)=(1/2:ℝ) := by rw [Real.exp_neg,Real.exp_log (by norm_num : 0<(2:ℝ))];norm_num
    rw [show -(J:ℝ)*Real.log 2=(J:ℝ)*(-Real.log 2) by ring,Real.exp_natCast_mul,he]
  change (1/2:ℝ)^J*Real.exp (C*degreeGateNormHorizon h)≤x^(-K)
  rw [hHalf,←Real.exp_add,Real.rpow_def_of_pos hx]
  exact Real.exp_le_exp.mpr (by
    have H := mul_le_mul_of_nonneg_left hSpan (show 0≤C by positivity)
    nlinarith only [H,hThresh])

def longInjectiveActualMiddleScore
    (n d q J : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop)
    (grad : Edge→ℝ) (b : ℝ) : ℝ :=
  2*(∑ e∈(physicalCompleteGraph n).toFinset.filter (fun e=>e∈G),
    grad e*(∑ z∈longInjectiveMiddleSelectedAt n d q J G e Select,
      degreeGateNativeMarkedCoefficient n d G 1 b z))/
      ((liveProposals (physicalCompleteOffers n) G).card:ℝ)

/-- Full actual root-and-dial bill, with factor two on the original
one-orientation mid-roster. No new orientation is introduced here. -/
theorem longInjective_actual_middle_step_bound
    (n d q D : ℕ) (hn : 3≤n) (G : Graph) (h K δ ρ : ℝ)
    (Select : DegreeGateHostMarkedObject→Prop) (grad : Edge→ℝ)
    (dial : ℝ≥0∞) [Fact (dial≤1)] (hh : 1≤h) (hhN : h≤(n:ℝ))
    (hD : (D:ℝ)≤3*h) (hδ₀ : 0≤δ) (hδ₁ : δ≤1/2) (hρ : 0≤ρ) (hρ₁ : 2*ρ≤1) :
    let T := liveProposals (physicalCompleteOffers n) G
    let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
    let C := physicalCatalog G T hw
    T.Nonempty →
    (∀ e∈G,|grad e|≤(n:ℝ)) →
    (∀ f p,(degreeGateFirstOffers T f p).card≤D) →
    (∀ (t : CutFace T) (j : ℕ),j≥q→∀ (f : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ s∈Icc (0:ℝ) 1,
      |(∏ b∈((degreeGateEdgeCatalog T).offers f.1)\Z,
        (1-((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock t.1 dial)
          j f.1 b s).toReal))-degreeGateModelQ h s|≤δ*degreeGateModelQ h s) →
    (∀ (t : CutFace T) (j : ℕ),j≥q→∀ (f : CutEdge G) (b : CutFace T),b∈C.offers f→
      ∀ s∈Icc (0:ℝ) 1,
        ((degreeGateEdgeCatalog T).gatedRegularHit (degreeGateFixedTypeClock t.1 dial)
          j f.1 b.1 s).toReal≤ρ) →
    |longInjectiveActualMiddleScore n d q (longInjectiveMiddleLogCut n K) G Select grad
        dial.toReal|≤ (972*Real.exp 1)*(n:ℝ)^(5-K) := by
  intro T hw C hLive hGrad hRows hRow hHit
  let x := (n:ℝ)
  let J := longInjectiveMiddleLogCut n K
  let E := (physicalCompleteGraph n).toFinset.filter (fun e=>e∈G)
  let B := 486*Real.exp 1*x^3*x^(-K)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hB : 0≤B := by unfold B;positivity
  have hCardE : (E.card:ℝ)≤x^2 := by
    have H : E.card≤n^2 := by
      calc
        _ ≤ (physicalCompleteGraph n).toFinset.card := Finset.card_filter_le _ _
        _ = n.choose 2 := by simp [physicalCompleteGraph,physicalCompleteEdges_card]
        _ ≤ _ := Nat.choose_le_pow n 2
    unfold x
    exact_mod_cast H
  have hOne : (1:ℝ)≤T.card := by exact_mod_cast hLive.card_pos
  have hQ0 : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hQ1 : degreeGateModelQ h 1≤1 := by
    unfold degreeGateModelQ
    apply Real.exp_le_one_iff.mpr
    have hlog := Real.log_nonneg (show 1≤1+2*h*1 by nlinarith)
    linarith
  have hPhase := longInjective_middle_log_tail_numeric n hn h K hh hhN
  let F (e : Edge) := grad e*(∑ z∈longInjectiveMiddleSelectedAt n d q J G e Select,
    degreeGateNativeMarkedCoefficient n d G 1 dial.toReal z)
  have hPoint (e : Edge) (he : e∈E) : |F e|≤B := by
    have hG := (mem_filter.mp he).2
    have H := longInjective_middle_root_tail n d q J D G e he Select dial h δ ρ
      hh hD hδ₀ hδ₁ hρ hρ₁ hRows hRow hHit
    have hR :
        |∑ z∈longInjectiveMiddleSelectedAt n d q J G e Select,
          degreeGateNativeMarkedCoefficient n d G 1 dial.toReal z|≤
        (486*Real.exp 1*x^2)*x^(-K) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (H.trans ?_)
      rw [mul_assoc]
      have hSq := pow_le_pow_left₀ (show 0≤h by linarith) hhN 2
      have hC := mul_le_mul (mul_le_mul_of_nonneg_left hSq
        (by positivity : 0≤486*Real.exp 1)) hQ1 hQ0
        (by positivity : 0≤486*Real.exp 1*x^2)
      exact mul_le_mul (hC.trans_eq (mul_one _)) hPhase (by positivity) (by positivity)
    unfold F
    rw [abs_mul]
    exact (mul_le_mul (hGrad e hG) hR (abs_nonneg _) hx.le).trans_eq (by unfold B;ring)
  have hFold : |∑ e∈E,F e|≤x^2*B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (sum_le_sum hPoint).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCardE hB)
  unfold longInjectiveActualMiddleScore
  change |2*(∑ e∈E,F e)/(T.card:ℝ)|≤_
  rw [abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (zero_le_one.trans hOne)]
  refine (div_le_self (by positivity) hOne).trans ?_
  refine (mul_le_mul_of_nonneg_left hFold (by norm_num)).trans_eq ?_
  unfold B
  calc
    _ = (972*Real.exp 1)*(x^(5:ℝ)*x^(-K)) := by
      rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      ring
    _ = _ := by rw [←Real.rpow_add hx, sub_eq_add_neg]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
