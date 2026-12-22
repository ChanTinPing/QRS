module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshBadMassStopped
public import TrueFourCycleIndependentOffShortSoleAliasActualFreshInfiniteRoot
public import TrueFourCycleIndependentOffShortActualExponentialColumnTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

set_option maxHeartbeats 900000 in
/-- Exact one-cell exponential debt, compared on the same signed
local monomial and real pivot column; the infinite tail is genuine. -/
theorem off_short_fresh_actual_root_kernel_tail
    (N d L a b J : ℕ) (G : Graph) (base : Offer) (shared : Bool) (h ζ : ℝ)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G,h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let S := degreeGateNormHorizon h
    (∑ e : CutEdge G, |offShortFreshActualRelaxedRoot N d L a b J G base shared h e-
      offShortFreshFixedInfiniteRoot N d L a b G base shared h e|) ≤
      degreeGateModelQ h 1*S*(∑ f : CutEdge G,
        S^(a+b)*|offShortFreshFixedForcing N d L a b G base shared h (a+b) f|)*
        ((2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2) := by
  intro S
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
  let P := physicalTransition G T hw h
  let q := degreeGateModelQ h 1
  let v f := offShortFreshFixedForcing N d L a b G base shared h (a+b) f
  let D (u : ℝ) (e f : CutEdge G) :=
    (exp ((-(S-u)) • P)) (Pi.single f 1) e -
      ∑ k∈range J, ((-(S-u))^k/(k.factorial:ℝ))*(P^k) (Pi.single f 1) e
  let V (e : CutEdge G) (u : ℝ) := ∑ f : CutEdge G, D u e f*((-u)^(a+b)*v f)
  let R := (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2
  have hp : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  have hR : 0≤R := by unfold R; positivity
  have hClock : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
  let : NormedAlgebra ℚ (ResourceOp (CutEdge G)) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hExp (e f : CutEdge G) :
      Continuous (fun u : ℝ => (exp ((-(S-u)) • P)) (Pi.single f 1) e) := by
    have hc : Continuous (fun u : ℝ => exp ((-(S-u)) • P)) :=
      NormedSpace.exp_continuous.comp
        ((continuous_const.sub continuous_id).neg.smul continuous_const)
    exact (continuous_apply e).comp (hc.clm_apply (continuous_const (y:=Pi.single f 1)))
  have hRead (e : CutEdge G) :
      offShortFreshActualRelaxedRoot N d L a b J G base shared h e-
        offShortFreshFixedInfiniteRoot N d L a b G base shared h e =
        q*(∫ u in (0:ℝ)..S,V e u) := by
    let X (u : ℝ) := ∑ f : CutEdge G,
      (exp ((-(S-u)) • P)) (Pi.single f 1) e*((-u)^(a+b)*v f)
    let Y (u : ℝ) := ∑ f : CutEdge G,
      (∑ k∈range J, (-(S-u))^k/(k.factorial:ℝ)*(P^k) (Pi.single f 1) e)*
        ((-u)^(a+b)*v f)
    have hX : Continuous X := by
      unfold X
      exact continuous_finsetSum _ (fun f _ => (hExp e f).mul (by fun_prop))
    have hY : Continuous Y := by unfold Y; fun_prop
    have hV : V e = fun u=>X u-Y u := by
      funext u
      unfold V D X Y
      simp only [sub_mul,Finset.sum_sub_distrib]
    have hInf : offShortFreshFixedInfiniteRoot N d L a b G base shared h e =
        -(q*(∫ u in (0:ℝ)..S,X u)) := by
      unfold offShortFreshFixedInfiniteRoot
      dsimp only
      apply congrArg (fun x : ℝ => -(q*x))
      apply intervalIntegral.integral_congr
      intro u _
      unfold X v
      apply Finset.sum_congr rfl
      intro f _
      apply congrArg (fun x : ℝ => (exp ((-(S-u)) • P)) (Pi.single f 1) e * x)
      rw [Finset.sum_eq_single (a+b)]
      · intro m _ hm
        simp [offShortFreshFixedForcing,hm]
      · simp
    let Jf (f : CutEdge G) (k : ℕ) (u : ℝ) :=
      (P^k) (Pi.single f 1) e*((-1:ℝ)^k*offFreshDividedPower k (S-u))*
        (h*h⁻¹^(1+a+b)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)*offFreshDividedPower (a+b) u)
    let K (f : CutEdge G) : ℝ :=
      (offShortFreshActualPortsAtPivot N d L a b G base shared f).card
    have hInt (f : CutEdge G) (k : ℕ) : IntervalIntegrable (Jf f k) volume 0 S := by
      apply Continuous.intervalIntegrable
      unfold Jf offFreshDividedPower
      fun_prop
    have hRowY (u : ℝ) : Y u = ∑ f : CutEdge G,K f*∑ k∈range J,Jf f k u := by
      unfold Y
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      unfold Jf offFreshDividedPower v offShortFreshFixedForcing K
      rw [ite_eq_left rfl,show (-(S-u))^k=(-1:ℝ)^k*(S-u)^k by rw [←mul_pow,neg_one_mul],
        show (-u)^(a+b)=(-1:ℝ)^(a+b)*u^(a+b) by rw [←mul_pow,neg_one_mul] ]
      ring
    have hFin : offShortFreshActualRelaxedRoot N d L a b J G base shared h e =
        -(q*(∫ u in (0:ℝ)..S,Y u)) := by
      rw [off_short_actual_fresh_relaxed_root_kernel N d L a b J G base shared h hp e]
      have hEq : Y = fun u=>∑ f : CutEdge G,K f*∑ k∈range J,Jf f k u := funext hRowY
      rw [hEq,intervalIntegral.integral_finsetSum]
      · apply congrArg (fun x : ℝ => -(q*x))
        apply Finset.sum_congr rfl
        intro f _
        rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (fun k _=>hInt f k)]
      · intro f _
        apply Continuous.intervalIntegrable
        apply continuous_const.mul
        apply continuous_finsetSum
        intro k _
        unfold Jf offFreshDividedPower
        fun_prop
    rw [hInf,hFin,hV,intervalIntegral.integral_sub (hX.intervalIntegrable _ _) (hY.intervalIntegrable _ _)]
    ring
  have hCont (e : CutEdge G) : Continuous (V e) := by
    unfold V D
    apply continuous_finsetSum
    intro f _
    apply Continuous.mul
    · exact (hExp e f).sub (by fun_prop)
    · fun_prop
  have hAt (u : ℝ) (hu : u∈Icc (0:ℝ) S) :
      (∑ e : CutEdge G,|V e u|) ≤ R*(∑ f : CutEdge G,S^(a+b)*|v f|) := by
    calc
      _ ≤ ∑ e : CutEdge G,∑ f : CutEdge G,|D u e f| * (S^(a+b)*|v f|) := by
        apply Finset.sum_le_sum
        intro e _
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f _=>?_ )
        rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg hu.1]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 _) (abs_nonneg _)) (abs_nonneg _)
      _ = ∑ f : CutEdge G,(∑ e : CutEdge G,|D u e f|)*(S^(a+b)*|v f|) := by
        rw [Finset.sum_comm]; simp only [Finset.sum_mul]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun f _=>mul_le_mul_of_nonneg_right
          (off_short_actual_exponential_column_tail G T hw h S ζ u J f
            hh hζ hu.1 hu.2 hSmall hClock hRow) (by positivity)
  simp only [hRead,abs_mul,abs_of_nonneg hq,←Finset.mul_sum]
  calc
    _ ≤ q*(∑ e : CutEdge G,∫ u in (0:ℝ)..S,|V e u|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _=>by
        simpa only [Real.norm_eq_abs] using
          (intervalIntegral.norm_integral_le_integral_norm (f:=V e) hS)) hq
    _ = q*(∫ u in (0:ℝ)..S,∑ e : CutEdge G,|V e u|) := by
      rw [intervalIntegral.integral_finsetSum (fun e _=>(hCont e).abs.intervalIntegrable _ _)]
    _ ≤ q*(∫ _ in (0:ℝ)..S,R*(∑ f : CutEdge G,S^(a+b)*|v f|)) := by
      exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hS
        ((continuous_finsetSum _ fun e _ => (hCont e).abs).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hAt) hq
    _ = _ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      unfold R v q
      simp only [← Finset.mul_sum]
      ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
