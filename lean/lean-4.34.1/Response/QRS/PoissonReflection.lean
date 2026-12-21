module

public import Response.QRS.LazyReflection
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-!
# Poisson backgrounds from fixed-count reflection

The two-sided estimate is for a genuine Poisson series, including at
zero rate. No odd-shift positivity or spectral assumption is needed.
-/

open Finset
noncomputable section
namespace Response.QRS.Reflection

private def bin (f : ℕ → ℝ) (n : ℕ) :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * f j

private theorem pascal (f : ℕ → ℝ) (n : ℕ) :
    bin f (n+1) = 2 * bin (fun i => (f i + f (i+1))/2) n := by
  unfold bin
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul,
    Nat.choose_succ_succ, Nat.cast_add, add_mul, sum_add_distrib]
  have h : ∑ i ∈ range (n+1), (n.choose (i+1) : ℝ) * f (i+1) + f 0 =
      ∑ i ∈ range (n+1), (n.choose i : ℝ) * f i := by
    have e := sum_range_succ' (fun i => (n.choose i : ℝ) * f i) (n+1)
    rw [sum_range_succ] at e
    simpa using e.symm
  rw [add_assoc, h, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

variable {X G : Type*} [AddCommMonoid G] {ι : Type} [Fintype ι]
variable {K : X → X → G → ℝ}


private theorem origin_pascal (K : X → X → G → ℝ)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) (n : ℕ) :
    bin (fun i => quad K (i • r) x u c) (n+1) =
    2 * bin (fun i => quad (half K r true) (i • r) x u c) n := by
    rw [pascal]
    have e : (fun i : ℕ => (quad K (i • r) x u c + quad K ((i+1) • r) x u c)/2)
        = fun i => quad (half K r true) (i • r) x u c := by
      funext i
      simp only [quad,half,ite_true,add_nsmul,one_smul,mul_div_assoc',mul_add,
        add_assoc,add_comm r]
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
    rw [e]

private theorem bin0 (f : ℕ → ℝ) : bin f 0 = f 0 := by simp [bin]
private theorem bin1 (f : ℕ → ℝ) : bin f 1 = f 0 + f 1 := by rw [pascal,bin0]; ring
private theorem bin2 (f : ℕ → ℝ) : bin f 2 = f 0 + 2*f 1 + f 2 := by rw [pascal,bin1]; ring

/-- Adjacent upper bound and all squared affine tests on the shifted coefficients. -/
private theorem prices (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) (n : ℕ) (q : ℝ) :
    let b := bin (fun i => quad K (i • r) x u c)
    b (n+1) ≤ 2*b n ∧ 2*(1+q)*b (n+1) ≤ b (n+2)+(1+q)^2*b n := by
  induction n generalizing K with
  | zero =>
    have pol (a : ℝ) : 2*a*quad K r x u c ≤
        a^2*quad K 0 x u c + quad K (r+r) x u c := by
      have h0 := hp (Sum.elim x x) (Sum.elim u (fun i => r+u i))
        (Sum.elim (fun i => a*c i) (fun i => -c i))
      simp only [quad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_add] at h0
      rw [← sub_nonneg]
      refine h0.trans_eq ?_
      simp only [quad,zero_add,mul_sum,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [show u i + (r+u j) = r+u i+u j by ac_rfl,
          show r+u i+(r+u j) = r+r+u i+u j by ac_rfl]
      ring
    dsimp only
    rw [bin0,bin1,bin2,zero_smul,one_smul,two_nsmul]
    exact ⟨by linarith [(abs_le.mp (hp.absolute hb r x u c)).2],by linarith [pol q]⟩
  | succ n ih =>
    have h := ih (hp.half_pos hb r true) (hb.half_bound r true)
    dsimp only at h ⊢
    rw [origin_pascal K r x u c (n+1),origin_pascal K r x u c n,
      origin_pascal K r x u c (n+2)]
    constructor <;> linarith

private theorem envelopes (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) (q : ℝ)
    (he : quad K r x u c = q * quad K 0 x u c) (hq : -1 ≤ q) (n : ℕ) :
    let b := bin (fun i => quad K (i • r) x u c)
    (1+q)^n * quad K 0 x u c ≤ b n ∧
    b n ≤ 2^n * ((1+q)/2 * quad K 0 x u c) +
      0^n * ((1-q)/2 * quad K 0 x u c) := by
  let b := bin (fun i => quad K (i • r) x u c)
  have h0 : b 0 = quad K 0 x u c := by unfold b;rw [bin0,zero_smul]
  have h1 : b 1 = (1+q)*quad K 0 x u c := by unfold b;rw [bin1,zero_smul,one_smul,he];ring
  unfold b at h0 h1
  have hnon : 0 ≤ 1+q := by linarith
  have hl (k : ℕ) : (1+q)*b k ≤ b (k+1) := by
    induction k with
    | zero => unfold b;rw [h0,h1]
    | succ k ih =>
      have h : 2*(1+q)*b (k+1) ≤ b (k+2)+(1+q)^2*b k := (prices hp hb r x u c k q).2
      linarith [mul_le_mul_of_nonneg_left ih hnon]
  constructor
  · induction n with
    | zero => rw [pow_zero,one_mul,h0]
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih hnon).trans (hl n)
  · induction n with
    | zero => rw [h0]; exact le_of_eq (by ring)
    | succ n ih =>
      match n with
      | 0 => rw [show 0+1=(1:ℕ) by rfl,h1]; exact le_of_eq (by ring)
      | m+1 =>
        have h : b (m+1+1) ≤ 2*b (m+1) := (prices hp hb r x u c (m+1) q).1
        refine h.trans ((mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
        simp only [zero_pow (Nat.succ_ne_zero _),pow_succ]
        ring
private theorem coeff (g : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), (t^k / k.factorial * g k) *
       (t^(n-k) / (n-k).factorial)) = t^n / n.factorial * bin g n := by
  unfold bin
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have e : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n-k).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have p : t^k * t^(n-k) = t^n := by rw [← pow_add,Nat.add_sub_of_le h]
  have hk' : (0:ℝ) < k.factorial := by positivity
  have hn' : (0:ℝ) < n.factorial := by positivity
  have hd' : (0:ℝ) < (n-k).factorial := by positivity
  field_simp
  rw [← e,← p]
  ring

/-- Poisson transform of a real test with count intensity t. -/
def poisson (t : ℝ) (g : ℕ → ℝ) :=
  Real.exp (-t) * ∑' n, (t^n / n.factorial * g n)


private theorem transformed {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ g 0)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n => t^n/n.factorial * bin g n) (Real.exp (2*t) * poisson t g) := by
  let p := fun n : ℕ => t^n/(n.factorial : ℝ)
  let f := fun n : ℕ => p n * g n
  have h0 (n : ℕ) : 0 ≤ p n := by unfold p; positivity
  have hs : HasSum p (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hp : Summable fun n => ‖p n‖ := by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (h0 _)] using
      (show Summable p from hs.summable)
  have hf : Summable fun n => ‖f n‖ := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (f:=fun n => p n * g 0) _ (hs.summable.mul_right _)
    intro n
    rw [Real.norm_eq_abs,show f n=p n * g n from rfl, abs_mul,abs_of_nonneg (h0 n)]
    exact mul_le_mul_of_nonneg_left (hg _) (h0 _)

  have h := hasSum_sum_range_mul_of_summable_norm hf hp
  have e : Real.exp (2*t) * poisson t g = (∑' n, f n) * ∑' n, p n := by
    unfold poisson
    rw [← mul_assoc,← Real.exp_add,show 2*t + -t = t by ring,mul_comm,hs.tsum_eq]
  rw [e]
  exact h.congr_fun (fun n => (coeff g t n).symm)

private theorem egf (t a v : ℝ) : HasSum
    (fun n : ℕ => (t^n/n.factorial)*(a^n*v)) (Real.exp (a*t) * v) := by
  rw [Real.exp_eq_exp_ℝ]
  apply ((NormedSpace.expSeries_div_hasSum_exp (a*t)).mul_right v).congr_fun
  intro n
  simp only [mul_pow]
  ring

/-- Sharp two-sided Poisson estimate from just the first two counts.
The parameter q is the signed one-step ratio, not a probability. -/
theorem Origin.poisson_one_step (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) {q t : ℝ}
    (he : quad K r x u c = q * quad K 0 x u c) (hq : -1 ≤ q) (ht : 0 ≤ t) :
    let F := poisson t fun n => quad K (n • r) x u c
    let B := quad K 0 x u c
    Real.exp ((q-1)*t)*B ≤ F ∧
      F ≤ (1+q)/2*B + Real.exp (-2*t)*((1-q)/2*B) := by
  let B := quad K 0 x u c
  let g := fun i : ℕ => quad K (i • r) x u c
  have h : ∀ n : ℕ, |g n| ≤ g 0 := by
    intro n
    unfold g
    rw [zero_smul]
    exact hp.absolute hb _ x u c
  have H := transformed h ht
  have lo := egf t (1+q) B
  have hi := (egf t 2 ((1+q)/2*B)).add (egf t 0 ((1-q)/2*B))
  have hc := envelopes hp hb r x u c q he hq
  have hpos : 0 < Real.exp (2*t) := Real.exp_pos _
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    rw [← mul_assoc,← Real.exp_add,show 2*t+(q-1)*t=(1+q)*t by ring]
    exact hasSum_le (fun n => mul_le_mul_of_nonneg_left (hc n).1 (by positivity)) lo H
  · apply le_of_mul_le_mul_left _ hpos
    rw [mul_add,← mul_assoc _ (Real.exp _),← Real.exp_add,show 2*t+-2*t=0*t by ring]
    refine hasSum_le (fun n => ?_) H hi
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hc n).2 (by positivity)

/-- Without one-step information the worst factors are exp(-2t) and one. -/
theorem Origin.poisson_bounds (hp : Origin K) (hb : AbsBudget K)
    (r : G) (x : ι → X) (u : ι → G) (c : ι → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let F := poisson t fun n => quad K (n • r) x u c
    Real.exp (-2*t) * quad K 0 x u c ≤ F ∧ F ≤ quad K 0 x u c := by
  let B := quad K 0 x u c
  let A := quad K r x u c
  have hab : |A| ≤ B := hp.absolute hb r x u c
  have h0 : 0 ≤ B := hp x u c
  obtain ⟨q, hl, hu, he⟩ : ∃ q : ℝ, -1 ≤ q ∧ q ≤ 1 ∧ A = q * B := by
    rcases h0.eq_or_lt with h|h
    · have ha : A = 0 := abs_nonpos_iff.mp (hab.trans h.ge)
      exact ⟨0,by norm_num,by norm_num,by rw [ha,zero_mul]⟩
    · obtain ⟨l,r'⟩ := abs_le.mp hab
      exact ⟨A/B,(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith),
        (div_mul_cancel₀ A h.ne').symm⟩
  have hs := hp.poisson_one_step hb r x u c he hl ht
  constructor
  · exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : -2 ≤ q-1) ht)) h0).trans hs.1
  · have hev : Real.exp (-2*t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hz : 0 ≤ (1-q)/2*B := mul_nonneg (by linarith) h0
    apply hs.2.trans
    change (1+q)/2*B + Real.exp (-2*t)*((1-q)/2*B) ≤ B
    linarith [mul_le_mul_of_nonneg_right hev hz]

end Response.QRS.Reflection
#print axioms Response.QRS.Reflection.Origin.poisson_one_step
#print axioms Response.QRS.Reflection.Origin.poisson_bounds
