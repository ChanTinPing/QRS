import Response.ER.Flow
open Real Finset Filter
noncomputable section
namespace Response.ER
variable {V I : Type} {k : ℕ}
variable [Fintype V] [Fintype I]

def edgeAction (k : ℕ) (p : V → ℝ) : Action V k :=
  ∑ i, p i • ∑ j, p j • act (edgeTrial k i j)
def scalarAction (V : Type) (hk : 2 ≤ k) (r : I → ℝ) (u : I → UnitInterval) : Action V k :=
  ∑ a, r a • ∑ b, r b • act (scalarTrial V hk (u a) (u b))
def pairAction (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) : Action V k :=
  (1/2:ℝ) • (edgeAction k p + scalarAction V hk r u)
def vertexAction (hk : 2 ≤ k) (i : V) (r : I → ℝ) (u : I → UnitInterval) : Action V k :=
  ∑ a, r a • act (unary hk i (u a))
def singleAction (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) : Action V k :=
  ∑ i, p i • vertexAction hk i r u

theorem single_apply (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) (f : Obs V k) :
    ⇑(singleAction hk p r u f) = singleOp hk p r u f := by
  funext E
  simp only [singleAction,vertexAction,singleOp,_root_.sum_apply,
    _root_.smul_apply,BoundedContinuousFunction.sum_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,act_apply]

theorem pair_apply (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) (f : Obs V k) :
    ⇑(pairAction hk p r u f) = pairOp hk p r u f := by
  funext E
  simp only [pairAction,edgeAction,scalarAction,pairOp,_root_.sum_apply,
    _root_.smul_apply,_root_.add_apply,
    BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,smul_eq_mul,act_apply]
  ring

omit [Fintype V] in
theorem action_power (A : Action V k) (S : (Ensemble V k → ℝ) → Ensemble V k → ℝ)
    (h : ∀ f : Obs V k, ⇑(A f) = S f) (f : Obs V k) (n : ℕ) :
    ⇑((A^n) f) = S^[n] f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,h,ih,Function.iterate_succ_apply']

theorem poisson_slots (hk : 2 ≤ k) {p : V → ℝ} {r : I → ℝ} (u : I → UnitInterval)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hp' : ∀ i, 0 ≤ p i)
    (hr' : ∀ a, 0 ≤ r a) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (E : Ensemble V k) :
    flow t (pairAction hk p r u) (payoff V k m) E ≤
      flow t (singleAction hk p r u) (payoff V k m) E := by
  apply hasSum_le _ (flow_apply _ _ _ _) (flow_apply _ _ _ _)
  intro n
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg ht _)
  rw [action_power _ _ (pair_apply hk p r u),action_power _ _ (single_apply hk p r u)]
  exact many_slots hk u hp hr hp' hr' m n E


omit [Fintype I] in
theorem mix_commute {R : Type} [NormedRing R] [NormedAlgebra ℝ R] (s : Finset I)
    (p : I → ℝ) (a : I → R) (b : R) (h : ∀ i ∈ s, Commute (a i) b) :
    Commute (∑ i ∈ s, p i • a i) b :=
  Commute.sum_left _ _ _ (fun i hi => (h i hi).smul_left _)

omit [Fintype V] [Fintype I] in
theorem act_mix (s : Finset I) (p : I → ℝ) (a : I → Action V k) (b : Action V k)
    (h : ∀ i ∈ s, Commute (a i) b) : Commute (∑ i ∈ s, p i • a i) b :=
  mix_commute s p a b h

theorem split_pair (hk : 2 ≤ k) (p : V → ℝ) (r : I → ℝ) (u : I → UnitInterval) (t : ℝ) :
    flow t (pairAction hk p r u) =
    flow (t/2) (edgeAction k p) * flow (t/2) (scalarAction V hk r u) := by
  apply flow_split (by ring)
  · rw [pairAction,smul_smul,smul_add,show t*(1/2)=t/2 by ring]
  unfold edgeAction scalarAction
  apply act_mix
  intro i _
  apply act_mix
  intro j _
  apply Commute.symm
  apply act_mix
  intro a _
  apply act_mix
  exact fun b _ => act_comm _ _

def meanScalar (k m : ℕ) (r : I → ℝ) (u : I → UnitInterval) :=
  ∑ a, r a * ∑ b, r b * (q k (u a) (u b))^(alpha m)

omit [Fintype V] in
theorem scalar_power (hk : 2 ≤ k) (r : I → ℝ) (u : I → UnitInterval)
    (m n : ℕ) (E : Ensemble V k) :
    ((scalarAction V hk r u)^n) (payoff V k m) E = (meanScalar k m r u)^n * payoff V k m E := by
  induction n generalizing E with
  | zero => simp
  | succ n ih =>
    have he (x y : UnitInterval) :
        payoff V k m (advance (scalarTrial V hk x y) E) =
          (q k x y)^(alpha m) * payoff V k m E := by
      change survival m (advance _ E) = _ * survival m E
      unfold survival
      rw [scalar_run,mul_comm]
      exact mul_rpow (q_pos hk x y).le (by
        obtain ⟨Γ,h,w,s,hw,_,hw'⟩ := E.rep
        let _ := h
        rw [hw']
        exact sum_nonneg fun o _ => mul_nonneg (hw o) (survives_mem _).1)
    rw [pow_succ',mul_apply_eq_comp]
    change (∑ a, r a • ∑ b, r b • act (scalarTrial V hk (u a) (u b)))
      (((scalarAction V hk r u)^n) (payoff V k m)) E = _
    simp only [_root_.sum_apply,_root_.smul_apply,
      BoundedContinuousFunction.sum_apply,BoundedContinuousFunction.smul_apply,smul_eq_mul,act_apply]
    simp_rw [ih,he]
    rw [pow_succ]
    simp only [meanScalar,mul_sum,sum_mul]
    simp only [mul_assoc,mul_comm,mul_left_comm]

omit [Fintype V] in
theorem scalar_flow (hk : 2 ≤ k) (r : I → ℝ) (u : I → UnitInterval)
    (m : ℕ) (t : ℝ) (E : Ensemble V k) :
    flow t (scalarAction V hk r u) (payoff V k m) E =
      exp (t*(meanScalar k m r u-1)) * payoff V k m E := by
  apply (flow_apply _ _ _ _).unique
  apply ((poisson_pgf t (meanScalar k m r u)).mul_right (payoff V k m E)).congr_fun
  intro n
  rw [scalar_power,mul_assoc]

theorem slots_bound (hk : 2 ≤ k) {p : V → ℝ} {r : I → ℝ} (u : I → UnitInterval)
    (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1) (hp' : ∀ i, 0 ≤ p i)
    (hr' : ∀ a, 0 ≤ r a) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (E : Ensemble V k) :
    exp (t/2*(meanScalar k m r u-1)) * flow (t/2) (edgeAction k p) (payoff V k m) E ≤
      flow t (singleAction hk p r u) (payoff V k m) E := by
  have h := poisson_slots hk u hp hr hp' hr' m ht E
  have he : flow (t/2) (scalarAction V hk r u) (payoff V k m) =
      exp (t/2*(meanScalar k m r u-1)) • payoff V k m :=
    BoundedContinuousFunction.ext (fun X => scalar_flow hk r u m (t/2) X)
  rw [split_pair,mul_apply_eq_comp,he,map_smul] at h
  exact h
end Response.ER
