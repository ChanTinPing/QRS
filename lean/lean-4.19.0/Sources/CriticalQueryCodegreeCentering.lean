module

public import CriticalQueryAdaptiveBinBudget
public import CriticalQueryExposureOverlap
@[expose] public section

/-!
# Actual host codegree-column centering
The constant in FIFO smoothing is forced by a real host's degree row,
not by the unconditional distribution of one fixed codegree.  The diagonal
is removed exactly, so one cannot silently replace it by a worst-case
distinct-label codegree bound.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section

def neighbors (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  hostHits G x univ

def degreeReal (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : ℝ := (neighbors G x).card

def codegreeOff (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℝ :=
  if x=y then 0 else (hostHits G x (neighbors G y)).card

/-- Exact host identity sum_{x≠y} codegree(x,y)=sum_{u~y}d(u)-d(y). -/
theorem real_codegree_column (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :
    (∑ x, codegreeOff G x y) + degreeReal G y =
      ∑ u ∈ neighbors G y, degreeReal G u := by
  have hid (x : V) : codegreeOff G x y + (if x=y then degreeReal G y else 0) =
      (hostHits G x (neighbors G y)).card := by
    by_cases h : x=y
    · subst x
      have he : hostHits G y (neighbors G y) = neighbors G y := by
        ext z
        simp [hostHits,neighbors]
      simp [codegreeOff,he,degreeReal]
    · simp [codegreeOff,h]
  have hs := sum_congr (rfl : (univ : Finset V) = univ) (fun x _ => hid x)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at hs
  rw [hs]
  simp only [degreeReal,neighbors,← Nat.cast_sum]
  exact_mod_cast (twoStep_incidence G (univ : Finset V) (neighbors G y))

theorem codegree_col_vs_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V) (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hdeg : ∀ v, |degreeReal G v-D| ≤ ε*D) :
    |(∑ x, codegreeOff G x y)-D^2| ≤ 3*ε*D^2+2*D := by
  have hy := hdeg y
  let d := degreeReal G y
  have hd : 0 ≤ d := by dsimp [d,degreeReal]; positivity
  have hd2 : d ≤ 2*D := by
    have := mul_le_mul_of_nonneg_right hε1 hD
    linarith [(abs_le.mp hy).2]
  have he : (∑ x, codegreeOff G x y)-D^2 =
      (∑ u ∈ neighbors G y, (degreeReal G u-D)) + (d-D)*D - d := by
    have hz := real_codegree_column G y
    dsimp [d] at *
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul]
    dsimp [degreeReal] at *
    linarith
  have hs : |∑ u ∈ neighbors G y, (degreeReal G u-D)| ≤ d*(ε*D) := by
    have hh := sum_le_sum (s := neighbors G y) (fun u _ => hdeg u)
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,nsmul_eq_mul,d,degreeReal] using hh
  have hm : |(d-D)*D| ≤ ε*D^2 := by
    rw [abs_mul,abs_of_nonneg hD]
    exact (mul_le_mul_of_nonneg_right (hdeg y) hD).trans_eq (by ring)
  rw [he,sub_eq_add_neg]
  have hA := abs_add_le ((∑ u ∈ neighbors G y, (degreeReal G u-D)) + (d-D)*D) (-d)
  rw [abs_neg,abs_of_nonneg hd] at hA
  have hB := abs_add_le (∑ u ∈ neighbors G y, (degreeReal G u-D)) ((d-D)*D)
  nlinarith [mul_le_mul_of_nonneg_right hd2 (show 0 ≤ ε*D by positivity)]

def coeff (c φ : V → ℝ) : ℝ :=
  (∑ z, c z*φ z)/(∑ z, (φ z)^2)

omit [DecidableEq V] in
theorem coefficient_center_exact (c φ : V → ℝ) (hφ : (∑ z, (φ z)^2) ≠ 0) :
    ∑ z, (c z-coeff c φ*φ z)*φ z = 0 := by
  have he (z : V) : (c z-coeff c φ*φ z)*φ z =
      c z*φ z-coeff c φ*(φ z)^2 := by ring
  simp_rw [he]
  simp only [sum_sub_distrib,← mul_sum,coeff,div_mul_cancel₀ _ hφ,sub_self]

omit [DecidableEq V] in
/-- Uniform Perron-vector distortion costs only its own sup error times
the positive column sum. No factor of the maximum codegree is introduced. -/
theorem coeff_perron_distortion [Nonempty V] (c φ : V → ℝ) (η : ℝ)
    (hη : 0 ≤ η) (hη2 : η ≤ 1/2)
    (hc : ∀ z, 0 ≤ c z) (hφ : ∀ z, |φ z-1| ≤ η) (x : V) :
    |coeff c φ*φ x-(∑ z,c z)/(Fintype.card V : ℝ)| ≤
      24*η*((∑ z,c z)/(Fintype.card V : ℝ)) := by
  let n : ℝ := Fintype.card V
  let A : ℝ := ∑ z,c z
  let Q : ℝ := ∑ z,(φ z)^2
  let S : ℝ := ∑ z,c z*φ z
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  have hA : 0 ≤ A := sum_nonneg (fun z _ => hc z)
  have hp (z : V) : 1/2 ≤ φ z := by linarith [(abs_le.mp (hφ z)).1]
  have hP (z : V) : φ z ≤ 3/2 := by linarith [(abs_le.mp (hφ z)).2]
  have hQ : n/4 ≤ Q := by
    have hh := sum_le_sum (s := (univ : Finset V))
      (fun z _ => show (1/4:ℝ) ≤ (φ z)^2 by nlinarith [hp z])
    simpa only [n,Q,sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,one_mul] using hh
  have hQ0 : 0 < Q := by linarith
  have hS : |S-A| ≤ η*A := by
    have he : S-A = ∑ z, c z*(φ z-1) := by
      simp only [S,A,mul_sub,sum_sub_distrib,mul_one]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    have hh := sum_le_sum (s := (univ : Finset V))
      (fun z _ => mul_le_mul_of_nonneg_left (hφ z) (hc z))
    simp only [abs_mul,fun z => abs_of_nonneg (hc z)]
    exact hh.trans_eq (by rw [← sum_mul]; change A*η = η*A; ring)
  have hN : |Q-n| ≤ (5/2)*η*n := by
    have he : Q-n = ∑ z, ((φ z)^2-1) := by
      simp [Q,n,sum_sub_distrib]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    have hv (z : V) : |(φ z)^2-1| ≤ (5/2)*η := by
      rw [show (φ z)^2-1=(φ z-1)*(φ z+1) by ring,abs_mul,
        abs_of_nonneg (by linarith [hp z] : 0 ≤ φ z+1)]
      have h0 := abs_nonneg (φ z-1)
      nlinarith [mul_le_mul_of_nonneg_right (hφ z) (show 0 ≤ φ z+1 by linarith [hp z]),
        mul_le_mul_of_nonneg_left (show φ z+1 ≤ 5/2 by linarith [hP z]) hη]
    have hh := sum_le_sum (s := (univ : Finset V)) (fun z _ => hv z)
    simpa only [sum_const,card_univ,nsmul_eq_mul,n,mul_comm (Fintype.card V : ℝ)] using hh
  have hC : |S/Q-A/n| ≤ 14*η*(A/n) := by
    have he : S/Q-A/n = ((S-A)*n-A*(Q-n))/(Q*n) := by
      field_simp [hn.ne',hQ0.ne']
      ring
    rw [he,abs_div,abs_of_pos (mul_pos hQ0 hn)]
    apply (div_le_iff₀ (mul_pos hQ0 hn)).mpr
    have hh := abs_sub_le ((S-A)*n) 0 (A*(Q-n))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hn.le,abs_of_nonneg hA] at hh
    have h1 := mul_le_mul_of_nonneg_right hS hn.le
    have h2 := mul_le_mul_of_nonneg_left hN hA
    have h3 := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 14*η*A by positivity)
    rw [show 14*η*(A/n)*(Q*n) = 14*η*A*Q by field_simp [hn.ne']; ring]
    linarith
  have hCoeffEq : S/Q*φ x-A/n = (S/Q-A/n)*φ x + (A/n)*(φ x-1) := by ring
  change |S/Q*φ x-A/n| ≤ _
  rw [hCoeffEq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [hp x] : 0 ≤ φ x),
    abs_of_nonneg (by positivity : 0 ≤ A/n)]
  have h1 := mul_le_mul_of_nonneg_right hC (show 0 ≤ φ x by linarith [hp x])
  have h2 := mul_le_mul_of_nonneg_left (hP x) (show 0 ≤ 14*η*(A/n) by positivity)
  have h3 := mul_le_mul_of_nonneg_left (hφ x) (show 0 ≤ A/n by positivity)
  change _ ≤ 24*η*(A/n)
  nlinarith [mul_nonneg hη (show 0 ≤ A/n by positivity)]

#print axioms real_codegree_column
#print axioms codegree_col_vs_degree
#print axioms coeff_perron_distortion
end
end JSP960.CriticalQuery.FixedSample

