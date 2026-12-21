module

public import Response.SATSign.SchurPrior
public import Response.SATSign.TailSchur
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

namespace Response.SATSign.Schur
open Finset MeasureTheory Response.ER

noncomputable def binMass (p : ℝ) (a k : ℕ) : ℝ :=
  (a.choose k:ℝ)*p^k*(1-p)^(a-k)

theorem binMass_succ (p : ℝ) (a k : ℕ) :
    binMass p (a+1) k = (1-p)*binMass p a k +
      if k=0 then 0 else p*binMass p a (k-1) := by
  cases k with
  | zero => simp [binMass,pow_succ]; ring
  | succ k =>
    simp only [binMass,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,Nat.choose_succ_succ,Nat.cast_add]
    by_cases hk : k<a
    · have h' : a-k=a-(k+1)+1 := by omega
      rw [show a+1-(k+1)=a-k by omega,h',pow_succ (1-p),pow_succ p]
      ring
    · have h0 : a.choose (k+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [h0,Nat.cast_zero,add_zero,zero_mul,mul_zero,zero_add]
      rw [show a+1-(k+1)=a-k by omega,pow_succ p]
      ring

noncomputable def binTest (p : ℝ) (a : ℕ) (val : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (a+1), val k * binMass p a k

theorem binTest_step (p : ℝ) (a : ℕ) (f : ℕ → ℝ) :
    binTest p (a+1) f = (1-p)*binTest p a f + p*binTest p a (fun i => f (i+1)) := by
  unfold binTest
  simp_rw [binMass_succ p a,mul_add,sum_add_distrib]
  have hR : (∑ k ∈ range (a+1+1), f k*(if k=0 then 0 else p*binMass p a (k-1))) =
      p * ∑ k ∈ range (a+1), f (k+1)*binMass p a k := by
    rw [sum_range_succ',mul_sum]
    simp only [Nat.add_sub_cancel_right,Nat.succ_ne_zero,Nat.add_one_ne_zero,ite_false,ite_true,mul_zero,add_zero]
    apply sum_congr rfl
    intro _ _
    ring
  rw [hR]
  congr 1
  rw [sum_range_succ,mul_sum]
  have h0 : binMass p a (a+1)=0 := by simp [binMass,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a)]
  rw [h0,mul_zero,mul_zero,add_zero]
  apply sum_congr rfl
  intro _ _
  ring

theorem binMass_nonneg {p : ℝ} (hp : 0≤p) (hp' : p≤1) (a k : ℕ) :
    0 ≤ binMass p a k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem binTest_const_one (p : ℝ) (a : ℕ) :
    binTest p a (fun _ => 1) = 1 := by
  induction a with
  | zero => simp [binTest,binMass]
  | succ a ih => rw [binTest_step,ih]; ring

theorem binTest_mono {p : ℝ} (hp : 0≤p) (hp' : p≤1) (a : ℕ) {f g : ℕ → ℝ}
    (h : ∀ k, f k≤g k) : binTest p a f ≤ binTest p a g :=
  sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (h k) (binMass_nonneg hp hp' a k)

theorem binTest_antitone {p : ℝ} (hp : 0≤p) (hp' : p≤1) {f : ℕ → ℝ} (hf : Antitone f) :
    Antitone (fun a => binTest p a f) := by
  apply antitone_nat_of_succ_le
  intro a
  rw [binTest_step]
  have h := mul_le_mul_of_nonneg_left (binTest_mono hp hp' a (fun k => hf (Nat.le_succ k))) hp
  linarith

/-- Number of observed trials before the (n+1)st success. -/
noncomputable def waitMass (p : ℝ) (n a : ℕ) : ℝ := p*binMass p a n

noncomputable def waitTail (p : ℝ) (n a : ℕ) : ℝ :=
  binTest p a (fun k => if k≤n then 1 else 0)

theorem waitTail_step (p : ℝ) (n a : ℕ) :
    waitTail p n (a+1) = waitTail p n a - waitMass p n a := by
  unfold waitTail waitMass
  rw [binTest_step]
  have hS :
      binTest p a (fun k => if k+1≤n then 1 else 0) =
      binTest p a (fun k => if k≤n then 1 else 0)-binMass p a n := by
    unfold binTest
    by_cases hn : n∈range (a+1)
    · rw [← sum_erase_add _ _ hn]
      rw [← sum_erase_add _ _ hn]
      simp
      apply sum_congr rfl
      intro k hk
      have hk' := (mem_erase.mp hk).1
      by_cases he : k≤n
      · simp [he,show k<n by omega]
      · simp [he,show ¬k<n by omega]
    · have h0 : binMass p a n=0 := by
        simp only [mem_range] at hn
        simp [binMass,Nat.choose_eq_zero_of_lt (by omega : a<n)]
      rw [h0,sub_zero]
      apply sum_congr rfl
      intro k hk
      simp only [mem_range] at hn hk
      simp [show k+1≤n by omega,show k≤n by omega]
  rw [hS]
  ring

theorem waitTail_zero (p : ℝ) (n : ℕ) : waitTail p n 0 = 1 := by
  simp [waitTail,binTest,binMass]

theorem waitMass_hasSum {p : ℝ} (hp : 0<p) (hp' : p≤1) (n : ℕ) :
    HasSum (waitMass p n) 1 := by
  have hq : ‖1-p‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hp')]
    linarith
  have he := (hasSum_choose_mul_geometric_of_norm_lt_one n hq).mul_left (p^(n+1))
  have h1 : p^(n+1) * (1/(1-(1-p))^(n+1))=1 := by
    rw [show 1-(1-p)=p by ring, one_div,mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
  rw [h1] at he
  apply (hasSum_nat_add_iff' n).mp
  have h0 : (∑ a ∈ range n, waitMass p n a)=0 := by
    apply sum_eq_zero
    intro a ha
    simp [waitMass,binMass,Nat.choose_eq_zero_of_lt (mem_range.mp ha)]
  rw [h0,sub_zero]
  apply he.congr_fun
  intro a
  simp only [waitMass,binMass,add_comm a n]
  rw [show n+a-n=a by omega,pow_succ]
  ring

theorem waitMass_nonneg {p : ℝ} (hp : 0≤p) (hp' : p≤1) (n a : ℕ) :
    0 ≤ waitMass p n a := mul_nonneg hp (binMass_nonneg hp hp' a n)

theorem waitTail_eq_prefix (p : ℝ) (n a : ℕ) :
    waitTail p n a = 1 - ∑ k ∈ range a, waitMass p n k := by
  induction a with
  | zero => simp [waitTail_zero]
  | succ a ih =>
    rw [waitTail_step, ih, sum_range_succ]
    ring

theorem waitTail_eq_sum {p : ℝ} (hp : 0<p) (hp' : p≤1) (n a : ℕ) :
    waitTail p n a = ∑' k, waitMass p n (k+a) := by
  have h := waitMass_hasSum hp hp' n
  linarith only [waitTail_eq_prefix p n a, h.summable.sum_add_tsum_nat_add a, h.tsum_eq]

noncomputable def waitRow (p : ℝ) (n : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑' k, waitMass p n k * g k

/-- The sum-of-products proof of the row bound avoids an infinite Bernoulli
sample space. Only a decreasing true input and a finite certified envelope
are used. -/
theorem waitRow_cap {p : ℝ} (hp : 0<p) (hp' : p≤1)
    (n N : ℕ) {g G : ℕ → ℝ} (hg : Antitone g) (h0 : ∀ a, 0≤g a)
    (hG : ∀ a≤N, g a≤G a) :
    waitRow p n g ≤ G 0 + ∑ a ∈ range N, (G (a+1)-G a)*waitTail p n (a+1) := by
  have hM := waitMass_hasSum hp hp' n
  have hMe (a) := waitMass_nonneg hp.le hp' n a
  have hs : Summable (fun k => waitMass p n k * g k) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (hMe k) (h0 k))
      (fun k => mul_le_mul_of_nonneg_left (hg (Nat.zero_le _)) (hMe k))
      (hM.summable.mul_right (g 0))
  let J := fun a k : ℕ => if a<k then waitMass p n k*(G (a+1)-G a) else 0
  have hJshift (a k : ℕ) : J a (k+(a+1)) = waitMass p n (k+(a+1))*(G (a+1)-G a) := by
    simp [J,show a<k+(a+1) by omega]
  have hJsort (a : ℕ) : Summable (J a) := by
    apply (summable_nat_add_iff (a+1)).mp
    simpa only [hJshift] using (((summable_nat_add_iff (a+1)).mpr hM.summable).mul_right (G (a+1)-G a))
  have hJsum (a : ℕ) : (∑' k,J a k)=waitTail p n (a+1)*(G (a+1)-G a) := by
    have hZ : (∑ k ∈ range (a+1), J a k)=0 := by
      apply sum_eq_zero
      intro k hk
      simp [J,show ¬a<k by have := mem_range.mp hk; omega]
    rw [← (hJsort a).sum_add_tsum_nat_add (a+1),hZ,zero_add]
    simp_rw [hJshift,tsum_mul_right,waitTail_eq_sum hp hp' n]
  let F := fun k => waitMass p n k*G 0 + ∑ a ∈ range N,J a k
  have hFin (m : ℕ) :
      Summable (fun k => ∑ a ∈ range m,J a k) ∧
      (∑' k,∑ a ∈ range m,J a k) = ∑ a ∈ range m,∑' k,J a k := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [sum_range_succ]
      exact ⟨ih.1.add (hJsort m), by rw [Summable.tsum_add ih.1 (hJsort m),ih.2]⟩
  have hFs : Summable F := (hM.summable.mul_right _).add (hFin N).1
  have hscomp : (∑' k, waitMass p n k * g k) ≤ ∑' k,F k := by
    apply hs.tsum_le_tsum _ hFs
    intro k
    have hv := (hg (min_le_left k N)).trans (hG _ (min_le_right k N))
    rw [show F k = waitMass p n k * G (min k N) by
      unfold F
      rw [capped_difference_sum G k N,mul_add,mul_sum]
      congr 1
      apply sum_congr rfl
      intro a _
      by_cases ha : a<k <;> simp [J,ha]]
    exact mul_le_mul_of_nonneg_left hv (hMe k)
  unfold waitRow
  refine hscomp.trans (le_of_eq ?_)
  unfold F
  rw [Summable.tsum_add (hM.summable.mul_right _) (hFin N).1,
    tsum_mul_right,hM.tsum_eq,one_mul,(hFin N).2]
  simp_rw [hJsum,mul_comm (waitTail _ _ _)]

end Response.SATSign.Schur
