module

public import CriticalQueryPredictableRareStop
public import CriticalQuerySignedBatchMGF
@[expose] public section

/-!
# Probability ledger for sequential shared-priority degree tests

An adaptively aborted trial has lower/upper observable Boolean
certificates. Bounded one-step means give the same one-sided Chernoff
scales as independent trials without postulating independence of the
certificates. Used for both minimum and maximum terminal degree.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {A : Type*} [Fintype A]

def degreeTrialBit (b : Bool) : ℝ := if b then 1 else 0

def degreeTrialCount (mark : List A→A→Bool) (n : ℕ) (h : List A) (w : Path A n) : ℝ :=
  score (fun k x=>degreeTrialBit (mark k x)) (fun _=>true) n 0 h w

theorem degree_trial_exp_exact (P : FiniteLaw A) (mark : A→Bool) (θ : ℝ) :
    pathMean P (fun x=>Real.exp (θ*degreeTrialBit (mark x)))=
      1+probability P (fun x=>mark x=true)*(Real.exp θ-1) := by
  classical
  have h (x : A) : P.mass x*Real.exp (θ*degreeTrialBit (mark x))=
      P.mass x+(if mark x=true then P.mass x else 0)*(Real.exp θ-1) := by
    cases ht : mark x
    · simp [degreeTrialBit]
    · simp [degreeTrialBit]
      ring
  unfold pathMean probability
  simp_rw [h]
  rw [sum_add_distrib,P.total,sum_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : mark x=true <;> simp only [hx,ite_eq_left]

theorem degree_trial_exp_upper (P : FiniteLaw A) (mark : A→Bool) (θ p : ℝ) (hθ : 0≤θ)
    (h : probability P (fun x=>mark x=true)≤p) :
    pathMean P (fun x=>Real.exp (θ*degreeTrialBit (mark x)))≤Real.exp (p*(Real.exp θ-1)) := by
  rw [degree_trial_exp_exact]
  have hp : 0≤Real.exp θ-1 := sub_nonneg.mpr (by simpa only [Real.exp_zero] using
    (Real.exp_le_exp.mpr hθ : Real.exp 0≤Real.exp θ))
  exact (add_le_add_right (mul_le_mul_of_nonneg_right h hp) _).trans (by rw [add_comm 1]; exact Real.add_one_le_exp _ )

theorem degree_trial_exp_lower (P : FiniteLaw A) (mark : A→Bool) (θ p : ℝ) (hθ : 0≤θ)
    (h : p≤probability P (fun x=>mark x=true)) :
    pathMean P (fun x=>Real.exp (θ*(-degreeTrialBit (mark x))))≤Real.exp (p*(Real.exp (-θ)-1)) := by
  have hM : (fun x=>Real.exp (θ*(-degreeTrialBit (mark x))))=
      (fun x=>Real.exp ((-θ)*degreeTrialBit (mark x))) := by funext x; congr 1; ring
  rw [hM,degree_trial_exp_exact]
  have hp : Real.exp (-θ)-1≤0 := sub_nonpos.mpr (by simpa only [Real.exp_zero] using
    (Real.exp_le_exp.mpr (neg_nonpos.mpr hθ) : Real.exp (-θ)≤Real.exp 0))
  exact (add_le_add_right (mul_le_mul_of_nonpos_right h hp) _).trans (by rw [add_comm 1]; exact Real.add_one_le_exp _ )

theorem degree_selected_count_all (n j : ℕ) :
    selectedCount (fun _=>true) n j=n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [selectedCount,ite_true,ih]
    omega

omit [Fintype A] in
theorem degree_trial_count_negate (mark : List A→A→Bool) (n j : ℕ) (h : List A) (w : Path A n) :
    score (fun k x=>-degreeTrialBit (mark k x)) (fun _=>true) n j h w=
      -score (fun k x=>degreeTrialBit (mark k x)) (fun _=>true) n j h w := by
  induction n generalizing j h with
  | zero => simp [score]
  | succ n ih => simp [score,ih,add_comm]

theorem degree_trial_probability_equiv_eventMass (P : FiniteLaw A) (e : A→Prop) [DecidablePred e] :
    probability P e=eventMass P e := by
  classical
  unfold probability eventMass
  rw [sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : e x <;> simp [h]

theorem degree_adaptive_trial_upper_raw
    (K : List A→FiniteLaw A) (mark : List A→A→Bool) (p θ s : ℝ) (hθ : 0≤θ)
    (h : ∀ hist,probability (K hist) (fun x=>mark hist x=true)≤p)
    (n : ℕ) (hist : List A) :
    probability (pathLaw K hist n) (fun w=>s≤degreeTrialCount mark n hist w)≤
      Real.exp ((n:ℝ)*p*(Real.exp θ-1)-θ*s) := by
  classical
  rw [degree_trial_probability_equiv_eventMass]
  have hB := selected_chernoff K (fun k x=>degreeTrialBit (mark k x)) (fun _=>true) θ
    (p*(Real.exp θ-1)) s hθ
    (fun h0=>degree_trial_exp_upper (K h0) (mark h0) θ p hθ (h h0)) n 0 hist
  rw [degree_selected_count_all] at hB
  simp only [degreeTrialCount,mul_comm (n:ℝ),mul_assoc] at hB ⊢
  convert hB using 1; congr 1

theorem degree_adaptive_trial_lower_raw
    (K : List A→FiniteLaw A) (mark : List A→A→Bool) (p θ s : ℝ) (hθ : 0≤θ)
    (h : ∀ hist,p≤probability (K hist) (fun x=>mark hist x=true))
    (n : ℕ) (hist : List A) :
    probability (pathLaw K hist n) (fun w=>degreeTrialCount mark n hist w≤s)≤
      Real.exp ((n:ℝ)*p*(Real.exp (-θ)-1)+θ*s) := by
  classical
  rw [degree_trial_probability_equiv_eventMass]
  have hB := selected_chernoff K (fun k x=>-degreeTrialBit (mark k x)) (fun _=>true) θ
    (p*(Real.exp (-θ)-1)) (-s) hθ
    (fun h0=>degree_trial_exp_lower (K h0) (mark h0) θ p hθ (h h0)) n 0 hist
  simp_rw [degree_trial_count_negate] at hB
  simp only [degree_selected_count_all,neg_le_neg_iff,degreeTrialCount,
    mul_neg,sub_neg_eq_add,mul_comm (n:ℝ),mul_assoc] at hB ⊢
  convert hB using 1; congr 1

theorem degree_trial_exp_quadratic (t : ℝ) (ht : |t|≤1) :
    Real.exp t-1≤t+t^2 := by
  have h := (le_abs_self (Real.exp t-1-t)).trans (Real.abs_exp_sub_one_sub_id_le ht)
  linarith only [h]

theorem degree_trial_twelve_scale {q p δ : ℝ} (hq : 0≤q) (hp : 0≤p) (hP : p≤2*q)
    (hδ : 0≤δ) (hδ1 : δ≤1) (n : ℕ) :
    ((n:ℝ)*p*(Real.exp (δ/8)-1)-(δ/8)*((n:ℝ)*(p+δ*q))≤-(n:ℝ)*q*δ^2/16) ∧
    ((n:ℝ)*p*(Real.exp (-(δ/8))-1)+(δ/8)*((n:ℝ)*(p-δ*q))≤-(n:ℝ)*q*δ^2/16) := by
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  have ht : |δ/8|≤1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have hU := mul_le_mul_of_nonneg_left (degree_trial_exp_quadratic (δ/8) ht) (mul_nonneg hn hp)
  have hL := mul_le_mul_of_nonneg_left (degree_trial_exp_quadratic (-(δ/8)) (by rwa [abs_neg])) (mul_nonneg hn hp)
  have hsq := mul_le_mul_of_nonneg_right hP (by positivity : 0≤(n:ℝ)*δ^2)
  have hN : 0≤(n:ℝ)*q*δ^2 := by positivity
  constructor <;> nlinarith only [hU,hL,hsq,hN]

#print axioms degree_adaptive_trial_upper_raw
#print axioms degree_adaptive_trial_lower_raw
#print axioms degree_trial_twelve_scale
end
end JSP960.TerminalDegreeAdaptive
