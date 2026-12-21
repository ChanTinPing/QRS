module

public import ZigzagHighMarkIntegration
public import ZigzagTagOverlap
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

/-! Exact high-side mixed tag intensity and the cubic error in the
fully forced tag product. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {x k b : ℕ}

def highTagProb (b : ℕ) (β : ℝ) (a : Fin x → Bool × Bool) (side : Bool) (U : Finset (Fin x)) : ℝ :=
  β*(1+∑ v ∈ U, markSide (4*b) side (a v))

def highTagCrossMass (b : ℕ) (β : ℝ) (a : Fin x → Bool × Bool) : ℝ :=
  (∑ U ∈ (univ : Finset (Fin x)).powersetCard b, highTagProb b β a true U*highTagProb b β a false U)/
    (2:ℝ)^(b.choose 2)

def highForcedLog (A : Finset (Finset (Fin x))) (b : ℕ) (β : ℝ) (a : Fin x → Bool × Bool) : ℝ :=
  ∑ U ∈ A, (log (1-highTagProb b β a true U)+log (1-highTagProb b β a false U))

theorem highTagCrossMass_eq (hb : 2 ≤ b) (hxb : b ≤ x) (hk : 0 < k) (a : Fin x → Bool × Bool) :
    let β := topTilt x k b
    let s := actualMarkMean x k b
    highTagCrossMass b β a = topPoissonMean x k b +
      s*(∑ v, (markSide (4*b) true (a v)+markSide (4*b) false (a v)+
        markSide (4*b) true (a v)*markSide (4*b) false (a v))) +
      actualMarkCross x k b*offDiagonalMark (fun _ => markSide (4*b) true) (fun _ => markSide (4*b) false) a := by
  intro β s
  let X := (univ : Finset (Fin x))
  let S := topPoissonMean x k b
  let w (v : Fin x) := markSide (4*b) true (a v)
  let z (v : Fin x) := markSide (4*b) false (a v)
  have mQ : (2:ℝ)^(b.choose 2) ≠ 0 := by positivity
  have nc : (x.choose b:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hxb).ne'
  have kc : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have h : β^2/(2:ℝ)^(b.choose 2) = S/(x.choose b:ℝ) := by
    unfold β S topTilt
    rw [topPoissonMean_expected]
    unfold expected
    field_simp [mQ,nc,kc]
  have e (U : Finset (Fin x)) : highTagProb b β a true U*highTagProb b β a false U =
      β^2*((1+∑ v ∈ U, w v)*(1+∑ v ∈ U, z v)) := by unfold highTagProb w z; ring
  unfold highTagCrossMass
  simp_rw [e,← mul_sum]
  rw [← div_mul_eq_mul_div,h]
  have H := tag_overlap_normalized X hb (by simpa only [X,card_univ,Fintype.card_fin] using hxb) S w z
  unfold X at H
  rw [card_univ,Fintype.card_fin] at H
  rw [H]
  unfold offDiagonalMark actualMarkCross s actualMarkMean S w z
  have xn : (x:ℝ) ≠ 0 := by exact_mod_cast (show 0 < x by omega).ne'
  have xn' : (x:ℝ)-1 ≠ 0 := (sub_pos.mpr (show (1:ℝ) < x by exact_mod_cast (show 1 < x by omega))).ne'
  field_simp [xn,xn']

theorem highTagProb_bounds {β : ℝ} (βn : 0 ≤ β) (hb : 0 < b) {U : Finset (Fin x)} (hU : U.card = b)
    (a : Fin x → Bool × Bool) (side : Bool) :
    (3/4:ℝ)*β ≤ highTagProb b β a side U ∧ highTagProb b β a side U ≤ β*(1+4*(b:ℝ)^2) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have b1 : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have r1 : 1 ≤ (4:ℝ)*b := by linarith
  have lower (a : Bool × Bool) : -((4:ℝ)*b)⁻¹ ≤ markSide (4*b) side a := by
    unfold markSide
    generalize (if side then a.1 else a.2) = q
    cases q
    · exact le_rfl
    · unfold vertexMark
      rw [ite_eq_left rfl]
      linarith only [inv_nonneg.mpr (show (0:ℝ) ≤ 4*b by positivity),r1]
  have lo : -(1/4:ℝ) ≤ ∑ v ∈ U, markSide (4*b) side (a v) := by
    refine (le_of_eq ?_).trans (sum_le_sum (fun v _ => lower (a v)))
    rw [sum_const,nsmul_eq_mul,hU]
    field_simp [bp.ne']
  have hi : (∑ v ∈ U, markSide (4*b) side (a v)) ≤ 4*(b:ℝ)^2 := by
    refine (sum_le_sum (g:=fun _ => (4:ℝ)*b) fun v _ =>
      (le_abs_self _).trans (markSide_abs_le r1 side (a v))).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,hU]
    ring
  unfold highTagProb
  refine ⟨?_,mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) βn⟩
  rw [mul_comm (3/4:ℝ) β]
  exact mul_le_mul_of_nonneg_left (by linarith only [lo]) βn

theorem log_one_sub_quadratic_error {z : ℝ} (zn : 0 ≤ z) (small : z ≤ 1/2) :
    |log (1-z)+z+z^2/2| ≤ 2*z^3 := by
  have hb : |z| < 1 := by rw [abs_of_nonneg zn]; linarith
  have e := abs_log_sub_add_sum_range_le hb 2
  norm_num [Finset.sum_range_succ,abs_of_nonneg zn] at e
  refine (le_of_eq ?_).trans (e.trans ((div_le_iff₀ (by linarith)).mpr ?_))
  · congr 1
    ring
  · nlinarith only [mul_nonneg (pow_nonneg zn 3) (show 0 ≤ 1-2*z by linarith)]

theorem highForcedLog_error (A : Finset (Finset (Fin x))) (hb : 0 < b)
    (size : ∀ U ∈ A, U.card = b) {β : ℝ} (βn : 0 ≤ β)
    (small : β*(1+4*(b:ℝ)^2) ≤ 1/2) (a : Fin x → Bool × Bool) :
    |highForcedLog A b β a -
        (-(∑ U ∈ A, (highTagProb b β a true U+highTagProb b β a false U))+
          forcedQuadratic A (4*b) β a)| ≤ 4*(A.card:ℝ)*(β*(1+4*(b:ℝ)^2))^3 := by
  let z (U : Finset (Fin x)) (side : Bool) := highTagProb b β a side U
  have e (U : Finset (Fin x)) (side : Bool) :
      (-β^2/2)*(1+∑ v ∈ U, markSide (4*b) side (a v))^2 = -(z U side)^2/2 := by unfold z highTagProb; ring
  unfold highForcedLog forcedQuadratic
  rw [mul_sum]
  simp_rw [mul_add,e]
  rw [← sum_neg_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 4*(β*(1+4*(b:ℝ)^2))^3) (fun U hu => ?_)).trans_eq ?_)
  · have bnd (side : Bool) := highTagProb_bounds βn hb (size U hu) a side
    have nn (side : Bool) : 0 ≤ z U side := (mul_nonneg (by norm_num) βn).trans (bnd side).1
    have approx (side : Bool) := log_one_sub_quadratic_error (nn side) ((bnd side).2.trans small)
    have bound (side : Bool) : |log (1-z U side)+z U side+(z U side)^2/2| ≤ 2*(β*(1+4*(b:ℝ)^2))^3 :=
      (approx side).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nn side) (bnd side).2 3) (by norm_num))
    change |log (1-z U true)+log (1-z U false)- (-(z U true+z U false)+(-(z U true)^2/2+-(z U false)^2/2))| ≤ _
    rw [show log (1-z U true)+log (1-z U false)- (-(z U true+z U false)+(-(z U true)^2/2+-(z U false)^2/2)) =
      (log (1-z U true)+z U true+(z U true)^2/2)+(log (1-z U false)+z U false+(z U false)^2/2) by ring]
    exact (abs_add_le ..).trans ((add_le_add (bound true) (bound false)).trans_eq (by ring))
  · rw [sum_const,nsmul_eq_mul]
    ring

end Response.Zigzag.Replica.FibreRepair
