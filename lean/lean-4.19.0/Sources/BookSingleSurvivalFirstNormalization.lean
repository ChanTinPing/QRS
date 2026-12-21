module

public import BookSingleSurvivalGatedMoment
@[expose] public section

/-! # Finite numerical calibration of the assembled first moment -/
namespace JSP960.BookSingleSurvival.FirstNormalization
open JSP960.CodegreeMomentAssembly
open scoped BigOperators
noncomputable section

theorem choose_lower_from_pool (N k : ℕ) (D eps : ℝ) (hD : 0 ≤ D)
    (he1 : eps ≤ 1) (hN : (1-eps)*D ≤ ((N+1-k:ℕ):ℝ)) :
    (1-(k:ℝ)*eps)*(D^k/(k.factorial:ℝ)) ≤ (N.choose k:ℝ) := by
  have hf : 0 < (k.factorial:ℝ) := by positivity
  have hNumN := Nat.pow_sub_le_descFactorial N k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hNumN
  have hNum : ((N+1-k:ℕ):ℝ)^k ≤ (k.factorial:ℝ)*(N.choose k:ℝ) := by exact_mod_cast hNumN
  have hBern := one_add_mul_le_pow (by linarith : -2 ≤ -eps) k
  have hBern' : 1-(k:ℝ)*eps ≤ (1-eps)^k := by simpa only [mul_neg,sub_eq_add_neg] using hBern
  have hTop := (pow_le_pow_left₀ (mul_nonneg (by linarith) hD) hN k).trans hNum
  calc
    _ ≤ (1-eps)^k*(D^k/(k.factorial:ℝ)) := mul_le_mul_of_nonneg_right hBern' (by positivity)
    _ = ((1-eps)*D)^k/(k.factorial:ℝ) := by rw [mul_pow,mul_div_assoc]
    _ ≤ _ := (div_le_iff₀ hf).mpr (by simpa only [mul_comm] using hTop)

/-- One additive error budget for the first-moment normalization.
The four errors distinguish the exact cut pool, common prefix,
fixed-host cavity mass, and summed genuine collision risk. -/
theorem aggregate_mass_calibration
    (n N k : ℕ) (D a p goalMass qGuard loss epsN epsG epsA epsW : ℝ)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (eN : 0 ≤ epsN) (eG : 0 ≤ epsG) (eA : 0 ≤ epsA) (eW : 0 ≤ epsW)
    (hTot : (k:ℝ)*epsN+epsG+epsA+epsW ≤ 1) (hk : 1 ≤ k)
    (hN : (1-epsN)*D ≤ ((N+1-k:ℕ):ℝ))
    (hG : 1-epsG ≤ qGuard) (hW : loss ≤ epsW)
    (hA : (1-epsA) * (((n-2).choose k:ℕ):ℝ)*p^(2*k) ≤ a*(D^k/(k.factorial:ℝ)))
    (hMoment : (n.choose 2:ℝ)*a * ((N.choose k:ℝ)*qGuard-(D^k/(k.factorial:ℝ))*loss) ≤ goalMass) :
    (1-((k:ℝ)*epsN+epsG+epsA+epsW))*mass n k p ≤ goalMass := by
  let d := D^k/(k.factorial:ℝ)
  let e := (k:ℝ)*epsN
  let m := (((n-2).choose k:ℕ):ℝ)*p^(2*k)
  have hd : 0 ≤ d := by unfold d; positivity
  have hm : 0 ≤ m := by unfold m; positivity
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he' : epsN ≤ e := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK eN
  have he : 0 ≤ e := by unfold e; positivity
  change e+epsG+epsA+epsW ≤ 1 at hTot
  have hChoose := choose_lower_from_pool N k D epsN hD (by linarith) hN
  change (1-e)*d ≤ (N.choose k:ℝ) at hChoose
  have hg0 : 0 ≤ qGuard := by linarith
  have heq : (1-e)*d*qGuard ≥ (1-e)*d*(1-epsG) :=
    mul_le_mul_of_nonneg_left hG (mul_nonneg (by linarith) hd)
  have hC := mul_le_mul_of_nonneg_right hChoose hg0
  have hC' : d*(1-e-epsG) ≤ (N.choose k:ℝ)*qGuard := by
    calc
      _ ≤ (1-e)*d*(1-epsG) := by nlinarith only [mul_nonneg hd (mul_nonneg he eG)]
      _ ≤ _ := heq.trans hC
  have hP := mul_le_mul_of_nonneg_left hW hd
  have hdif := sub_le_sub hC' hP
  have hDiv : d*(1-e-epsG-epsW) ≤ (N.choose k:ℝ)*qGuard-d*loss :=
    (show d*(1-e-epsG-epsW) = d*(1-e-epsG)-d*epsW by ring).trans_le hdif
  have hb₀ : 0 ≤ 1-e-epsG-epsW := by linarith
  have hLm : (1-e-epsG-epsW-epsA)*m ≤ a*((N.choose k:ℝ)*qGuard-d*loss) := by
    calc
      _ ≤ (1-epsA)*m*(1-e-epsG-epsW) := by
        nlinarith only [mul_nonneg hm (mul_nonneg eA (show 0 ≤ e+epsG+epsW by positivity))]
      _ ≤ (a*d)*(1-e-epsG-epsW) := mul_le_mul_of_nonneg_right (by simpa [m,d,mul_assoc] using hA) hb₀
      _ = a*(d*(1-e-epsG-epsW)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDiv ha
  have hh := mul_le_mul_of_nonneg_left hLm (show 0 ≤ (n.choose 2:ℝ) by positivity)
  refine (?_ : _ ≤ (n.choose 2:ℝ)*a*((N.choose k:ℝ)*qGuard-d*loss)).trans hMoment
  convert hh using 1
  · unfold mass m e
    ring
  · ring

end
end JSP960.BookSingleSurvival.FirstNormalization

