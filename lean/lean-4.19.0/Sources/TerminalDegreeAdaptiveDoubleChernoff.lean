module

public import TerminalDegreeAdaptiveTrialTails
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable
noncomputable section
variable {Ω A : Type*} [Fintype Ω] [Fintype A]

theorem degree_adaptive_trial_upper
    (K : List A→FiniteLaw A) (mark : List A→A→Bool) (p q δ : ℝ)
    (hq : 0≤q) (hp : 0≤p) (hpQ : p≤2*q) (hδ : 0≤δ) (hδ1 : δ≤1)
    (h : ∀ hist,probability (K hist) (fun x=>mark hist x=true)≤p)
    (n : ℕ) (hist : List A) :
    probability (pathLaw K hist n) (fun w=>(n:ℝ)*(p+δ*q)≤degreeTrialCount mark n hist w)≤
      Real.exp (-(n:ℝ)*q*δ^2/16) :=
  (degree_adaptive_trial_upper_raw K mark p (δ/8) ((n:ℝ)*(p+δ*q)) (by positivity) h n hist).trans
    (Real.exp_le_exp.mpr (degree_trial_twelve_scale hq hp hpQ hδ hδ1 n).1)

theorem degree_adaptive_trial_lower
    (K : List A→FiniteLaw A) (mark : List A→A→Bool) (p q δ : ℝ)
    (hq : 0≤q) (hp : 0≤p) (hpQ : p≤2*q) (hδ : 0≤δ) (hδ1 : δ≤1)
    (h : ∀ hist,p≤probability (K hist) (fun x=>mark hist x=true))
    (n : ℕ) (hist : List A) :
    probability (pathLaw K hist n) (fun w=>degreeTrialCount mark n hist w≤(n:ℝ)*(p-δ*q))≤
      Real.exp (-(n:ℝ)*q*δ^2/16) :=
  (degree_adaptive_trial_lower_raw K mark p (δ/8) ((n:ℝ)*(p-δ*q)) (by positivity) h n hist).trans
    (Real.exp_le_exp.mpr (degree_trial_twelve_scale hq hp hpQ hδ hδ1 n).2)

def terminalSeedWitnessLaw (P : FiniteLaw Ω) (S : FiniteLaw A) (n : ℕ) :
    FiniteLaw (Ω×Path A n) :=
  join P (fun _=>pathLaw (fun _=>S) [] n)

def terminalSeedDegreeFraction (S : FiniteLaw A) (mark : Ω→A→Bool) (x : Ω) : ℝ :=
  probability S (fun a=>mark x a=true)

def terminalTruthTrialCount (mark : Ω→A→Bool) (n : ℕ) (z : Ω×Path A n) : ℝ :=
  degreeTrialCount (fun _ a=>mark z.1 a) n [] z.2

theorem terminal_seed_sum_bad_conditional_bound
    (P : FiniteLaw Ω) (S : FiniteLaw A) (n : ℕ) (bad : Ω→Prop)
    (e : Ω→Path A n→Prop) (b : ℝ) (hb : 0≤b)
    (h : ∀ x,bad x→probability (pathLaw (fun _=>S) [] n) (e x)≤b) :
    probability (terminalSeedWitnessLaw P S n) (fun z=>bad z.1 ∧ e z.1 z.2)≤b := by
  classical
  unfold terminalSeedWitnessLaw
  rw [probability_join]
  have hg (x : Ω) : probability (pathLaw (fun _=>S) [] n) (fun w=>bad x ∧ e x w)≤b := by
    by_cases hx : bad x
    · simpa only [hx,true_and] using h x hx
    · simpa only [hx,false_and,probability_const,ite_false] using hb
  calc
    _≤∑ x,P.mass x*b:=sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hg x) (P.nonneg x))
    _=b:=by rw [←sum_mul,P.total,one_mul]

theorem terminal_seed_witness_first_marginal
    (P : FiniteLaw Ω) (S : FiniteLaw A) (n : ℕ) (bad : Ω→Prop) :
    probability (terminalSeedWitnessLaw P S n) (fun z=>bad z.1)=probability P bad := by
  classical
  unfold terminalSeedWitnessLaw
  rw [probability_join]
  unfold probability
  apply sum_congr rfl
  intro x _
  by_cases hx : bad x <;> simp [hx,FiniteLaw.total]

/-- Truth bits are computed on the very same terminal graph and the
same independent seeds. The only extra two inputs are obtained by the
lower/upper certificates on the sampled shared-priority transcript. -/
theorem actual_terminal_degree_double_chernoff
    (P : FiniteLaw Ω) (S : FiniteLaw A) (mark : Ω→A→Bool)
    (q δ : ℝ) (hq : 0≤q) (hδ : 0≤δ) (hδ3 : δ≤1/3) (n : ℕ)
    (hLower : probability (terminalSeedWitnessLaw P S n)
      (fun z=>terminalTruthTrialCount mark n z≤(n:ℝ)*(1-2*δ)*q)≤Real.exp (-(n:ℝ)*q*δ^2/16))
    (hUpper : probability (terminalSeedWitnessLaw P S n)
      (fun z=>(n:ℝ)*(1+2*δ)*q≤terminalTruthTrialCount mark n z)≤Real.exp (-(n:ℝ)*q*δ^2/16)) :
    probability P (fun x=>terminalSeedDegreeFraction S mark x≤(1-3*δ)*q ∨
      (1+3*δ)*q≤terminalSeedDegreeFraction S mark x)≤4*Real.exp (-(n:ℝ)*q*δ^2/16) := by
  let J := terminalSeedWitnessLaw P S n
  let θ := terminalSeedDegreeFraction S mark
  let b := Real.exp (-(n:ℝ)*q*δ^2/16)
  let kL := fun x=>θ x≤(1-3*δ)*q
  let kU := fun x=>(1+3*δ)*q≤θ x
  let uL := fun z=>terminalTruthTrialCount mark n z≤(n:ℝ)*(1-2*δ)*q
  let uU := fun z=>(n:ℝ)*(1+2*δ)*q≤terminalTruthTrialCount mark n z
  have bL' : probability J (fun z=>kL z.1∧(n:ℝ)*(1-2*δ)*q≤terminalTruthTrialCount mark n z)≤b := by
    refine terminal_seed_sum_bad_conditional_bound P S n kL (fun x w => (n:ℝ)*(1-2*δ)*q≤degreeTrialCount (fun _ a=>mark x a) n [] w) b (Real.exp_nonneg _) ?_
    intro x hx
    have h1 : (n:ℝ)*((1-3*δ)*q+δ*q)=(n:ℝ)*(1-2*δ)*q := by ring
    have hθ : 0≤(1-3*δ) := by linarith
    have hδ1 : δ≤1:=by linarith
    have hR : (1-3*δ)*q≤2*q := by nlinarith [mul_nonneg hδ hq]
    have H := degree_adaptive_trial_upper (fun _=>S) (fun _ a=>mark x a) ((1-3*δ)*q) q δ
      hq (mul_nonneg hθ hq) hR hδ hδ1 (fun _=>hx) n []
    rwa [h1] at H
  have bU' : probability J (fun z=>kU z.1∧terminalTruthTrialCount mark n z≤(n:ℝ)*(1+2*δ)*q)≤b := by
    refine terminal_seed_sum_bad_conditional_bound P S n kU (fun x w => degreeTrialCount (fun _ a=>mark x a) n [] w≤(n:ℝ)*(1+2*δ)*q) b (Real.exp_nonneg _) ?_
    intro x hx
    have h1 : (n:ℝ)*((1+3*δ)*q-δ*q)=(n:ℝ)*(1+2*δ)*q := by ring
    have hδ1 : δ≤1:=by linarith
    have hR : (1+3*δ)*q≤2*q :=
      mul_le_mul_of_nonneg_right (by linarith) hq
    have H := degree_adaptive_trial_lower (fun _=>S) (fun _ a=>mark x a) ((1+3*δ)*q) q δ
      hq (by positivity) hR hδ hδ1 (fun _=>hx) n []
    rwa [h1] at H
  have hL : probability P kL≤b+b := by
    rw [←terminal_seed_witness_first_marginal P S n kL]
    refine (probability_mono J _ _ ?_).trans ((probability_union_le J _ _).trans
      (add_le_add hLower bL'))
    intro z hz
    rcases le_total (terminalTruthTrialCount mark n z) ((n:ℝ)*(1-2*δ)*q) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  have hU : probability P kU≤b+b := by
    rw [←terminal_seed_witness_first_marginal P S n kU]
    refine (probability_mono J _ _ ?_).trans ((probability_union_le J _ _).trans
      (add_le_add hUpper bU'))
    intro z hz
    rcases le_total ((n:ℝ)*(1+2*δ)*q) (terminalTruthTrialCount mark n z) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  calc
    _≤probability P kL+probability P kU := probability_union_le P kL kU
    _≤(b+b)+(b+b) := add_le_add hL hU
    _=_ := by unfold b; ring

#print axioms actual_terminal_degree_double_chernoff
end
end JSP960.TerminalDegreeAdaptive
