module

public import CriticalQueryRealMarkedPoisson
public import CriticalQueryActualRates
public import CriticalQueryAdaptiveBinBudget
public import CriticalQueryVisiblePathLift
@[expose] public section

/-!
# Final rate accounting for the finite critical query comparison
The main, order-one, offspring rate is charged quadratically. The mark
rates can vanish and are charged in absolute value. The true small-batch
and Poissonization costs are additive, independent of the number of bins.
-/
namespace JSP960.CriticalQuery.Poissonization
open Finset Predictable FixedSample
noncomputable section
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem poisson_bins_rate_error (a b : Option J→ℝ)
    (ha : ∀ i, 0≤a i) (hb : ∀ i, 0≤b i) (h : ℝ) (h0 : 0<h)
    (haa : h≤a none) (hbb : h≤b none) (W : ℕ) :
    hsq (poiColors a ha W) (poiColors b hb W) ≤
      (a none-b none)^2/(4*h) + ∑ j : J, |a (some j)-b (some j)| := by
  unfold poiColors
  apply (pi_hsq_le _ _).trans
  rw [Fintype.sum_option]
  exact add_le_add (window_hsq_le_quadratic _ _ _ h0 haa hbb _)
    (sum_le_sum fun j _ => window_hsq_le_abs _ _ (ha (some j)) (hb (some j)) _)

theorem real_marked_batch_ideal {V : Type*} [DecidableEq V] (U : Finset V) (k : ℕ)
    (xs : List V) (hn : xs.Nodup) (hu : ∀ x∈xs,x∈U) (hm : xs.length<U.card)
    (hk : k+1<U.card) (c : Fin xs.length→Option J) (W : ℕ)
    (b : Option J→ℝ) (hb : ∀ i, 0≤b i) (h : ℝ) (h0 : 0<h)
    (haa : h≤(bucketSize c none : ℝ)*(((k:ℝ)+1)/U.card)) (hbb : h≤b none) :
    let q : ℝ := ((k:ℝ)+1)/U.card
    let a : Option J→ℝ := fun i => bucketSize c i*q
    hsq (mapLaw (bitsLaw U (k+1) xs hk.le) (markedEval c W)) (poiColors b hb W) ≤
      8*((xs.length : ℝ)/((U.card : ℝ)-xs.length)) + 4*xs.length*q^2 +
      2*((a none-b none)^2/(4*h) + ∑ j : J, |a (some j)-b (some j)|) := by
  dsimp only
  let q : ℝ := ((k:ℝ)+1)/U.card
  let a : Option J→ℝ := fun i => bucketSize c i*q
  let aP : FiniteLaw (Option J→Option (Fin (W+2))) :=
    poiColors a (fun _ => by dsimp [a,q]; positivity) W
  apply (hsq_triangle_sq _ aP _).trans
  have h1 := real_marked_batch_Hsq U k xs hn hu hm hk c W
  have h2 := poisson_bins_rate_error a b (fun _ => by dsimp [a,q]; positivity) hb h h0 haa hbb W
  change hsq _ aP ≤ _ at h1
  change hsq aP _ ≤ _ at h2
  linarith

omit [DecidableEq J] in
/-- A change in leftover quota is paid only once per queue slot, not once
per age-bin: the central value and the count use a common deterministic
nominal rate. -/
theorem bin_quota_shift (raw size : J→ℝ) (q p c : ℝ) (hq : 0≤q)
    (hc : 0≤c) (hs : ∀ j, 0≤size j) :
    (∑ j, |q*raw j-p*c*size j|) ≤
      q*(∑ j, |raw j-c*size j|) + |q-p| * c*(∑ j, size j) := by
  have hh (j : J) : |q*raw j-p*c*size j| ≤
      q*|raw j-c*size j| + |q-p| * c*size j := by
    rw [show q*raw j-p*c*size j = q*(raw j-c*size j)+(q-p)*c*size j by ring]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul q,abs_mul _ (size j),abs_mul (q-p),
        abs_of_nonneg hq,abs_of_nonneg hc,abs_of_nonneg (hs j)])
  have h := sum_le_sum (s := (univ : Finset J)) (fun j _ => hh j)
  simpa only [sum_add_distrib,← mul_sum] using h

omit [DecidableEq J] in
/-- Lower-order bins are subtracted from the total offspring mean. The
quadratic budget for the large coordinate is still paid at the scale of
a true *signed* total-offspring discrepancy, plus squared sparse mass. -/
theorem unmarked_square_separate (a b : Option J→ℝ) :
    (a none-b none)^2 ≤
      2*((∑ i, a i)-(∑ i, b i))^2+2*(∑ j : J, |a (some j)-b (some j)|)^2 := by
  rw [Fintype.sum_option,Fintype.sum_option]
  let u := a none-b none
  let v := ∑ j : J, (a (some j)-b (some j))
  have hv : |v| ≤ ∑ j : J, |a (some j)-b (some j)| := abs_sum_le_sum_abs _ _
  have hv' : v^2 ≤ (∑ j : J, |a (some j)-b (some j)|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have he : a none+(∑ j : J,a (some j))-(b none+(∑ j : J,b (some j))) = u+v := by
    unfold u v
    rw [sum_sub_distrib]
    ring
  rw [he]
  change u^2 ≤ _
  nlinarith [sq_nonneg (u+2*v)]

#print axioms poisson_bins_rate_error
#print axioms real_marked_batch_ideal
#print axioms bin_quota_shift
#print axioms unmarked_square_separate
end
end JSP960.CriticalQuery.Poissonization
