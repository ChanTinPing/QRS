module

public import Response.ER.Early
@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Response.ER
variable {k : ℕ} {d : ℝ}

theorem cross_lower (hk : 2 ≤ k) (P Q : Law) :
    (1-wild P)*(1-wild Q)/k ≤ energy k P Q := by
  have hm (R : Law) (j : ℕ) : 0 ≤ moment R j :=
    integral_nonneg (fun u => pow_nonneg (sub_nonneg.mpr u.property.2) j)
  have hs := energy_series hk P Q
  have h := hs.summable.le_tsum 0 fun n _ =>
    mul_nonneg (by unfold coeff; positivity) (mul_nonneg (hm P _) (hm Q _))
  have he (R : Law) : moment R 1 = 1 - wild R := by
    have hi : Integrable (fun u : UnitInterval => u.val) R.toMeasure :=
      continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [moment,pow_one]
    rw [integral_sub (integrable_const _) hi]
    simp [wild]
  rw [hs.tsum_eq,Nat.zero_add,he,he] at h
  simp [coeff] at h
  exact le_trans (le_of_eq (by ring)) h

theorem energy_upper (hk : 2 ≤ k) (P Q : Law) :
    energy k P Q ≤ 1/((k:ℝ)-1) := by
  rw [energy_loss hk]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le_const (μ := P.toMeasure)
    (Filter.Eventually.of_forall (loss_bound hk Q))
  simp at h
  apply h.trans
  have t := log_discount hk (x := 0) le_rfl zero_le_one
  simp only [sub_zero,neg_div,one_div] at t
  rw [one_div]
  linarith

def left (k : ℕ) := (2*(k:ℝ)-1)*log k-2
def right (k : ℕ) := (2*(k:ℝ)-1)*log k
def tests (k : ℕ) := {P : Law | wild P ≤ 2/((k:ℝ)-1)}
def score (k : ℕ) (d : ℝ) := sInf (phi k d '' tests k)

theorem window (hk : 10000 ≤ k) (hd : d ∈ Icc (left k) (right k)) :
    0 < d ∧ ((k:ℝ)-1) * exp (-d*(1-2/((k:ℝ)-1))/k) ≤ 2/((k:ℝ)-1) := by
  have h := window_bound (x := k) (by exact_mod_cast hk) hd.1 hd.2
  exact ⟨h.1,h.2.1⟩

theorem endpoints (hk : 10000 ≤ k) : 0 < left k ∧ left k ≤ right k := by
  have h : left k ≤ right k := by unfold left right; linarith
  exact ⟨(window hk (left_mem_Icc.mpr h)).1,h⟩

theorem score_cont (hk : 10000 ≤ k) : ContinuousOn (score k) (Icc (left k) (right k)) := by
  have cs : IsCompact (tests k) := (isClosed_le wild_cont continuous_const).isCompact
  rw [continuousOn_iff_continuous_domRestrict]
  exact cs.continuous_sInf (f := fun x : Icc (left k) (right k) => phi k x.val)
    (continuous_box (by omega) (endpoints hk).1.le (endpoints hk).2)

theorem score_attained (hk : 10000 ≤ k) (hd : d ∈ Icc (left k) (right k)) :
    ∃ h : 0 < d, ∃ P ∈ tests k, P = transform (by omega : 2 ≤ k) h.le P ∧
      score k d = phi k d P ∧ ∀ Q ∈ tests k, score k d ≤ phi k d Q := by
  obtain ⟨h,h'⟩ := window hk hd
  have hx : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 < (k:ℝ)-1 := by linarith
  obtain ⟨P,hp,hf,hl⟩ := restricted_min (by omega : 2 ≤ k) h (by positivity) h'
  have he : IsLeast (phi k d '' tests k) (phi k d P) := by
    refine ⟨⟨P,hp,rfl⟩,?_⟩
    rintro _ ⟨R,hR,rfl⟩
    exact hl R hR
  exact ⟨h,P,hp,hf,he.csInf_eq,fun Q hQ => he.csInf_eq.trans_le (hl Q hQ)⟩

theorem test_decreases (hk : 10000 ≤ k) {P : Law} (hp : P ∈ tests k) :
    StrictAntiOn (fun x => phi k x P) (Icc (left k) (right k)) := by
  have hk' : 2 ≤ k := by omega
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro x hx
    exact (density_derivative hk' (window hk hx).1 P).continuousAt.continuousWithinAt
  intro x hx
  obtain ⟨hd,hb⟩ := window hk (interior_subset hx)
  rw [(density_derivative hk' hd P).deriv]
  have hw := invariant hk' hd.le hb hp
  have hx' : (10000:ℝ) ≤ k := by exact_mod_cast hk
  have hm : 0 < (k:ℝ)-1 := by linarith
  have h0 : 0 < (k:ℝ) := by linarith
  have hr : 2/((k:ℝ)-1) ≤ 1/4 := by rw [div_le_iff₀ hm]; linarith
  change wild P ≤ 2/((k:ℝ)-1) at hp
  apply sub_neg.mpr
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (energy_upper hk' P P) (by norm_num)) ?_
  apply lt_of_lt_of_le _ (cross_lower hk' _ _)
  refine lt_of_lt_of_le (b := ((3:ℝ)/4)*(3/4)/k) ?_
    (div_le_div_of_nonneg_right (mul_le_mul (by linarith) (by linarith)
      (by norm_num) (by linarith)) h0.le)
  field_simp
  linarith

theorem score_decreases (hk : 10000 ≤ k) : StrictAntiOn (score k) (Icc (left k) (right k)) := by
  intro x hx y hy hxy
  obtain ⟨_,P,hp,_,he,_⟩ := score_attained hk hx
  obtain ⟨_,_,_,_,_,hm⟩ := score_attained hk hy
  rw [he]
  exact lt_of_le_of_lt (hm P hp) (test_decreases hk hp hx hy hxy)

theorem test_criterion (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (hd : d ∈ Icc (left k) (right k)) :
    (∃ P, phi k d P < 0) ↔ score k d < 0 := by
  obtain ⟨h,P,_,_,he,hm⟩ := score_attained hk hd
  constructor
  · rintro ⟨Q,hQ⟩
    obtain ⟨R,hR,hmin⟩ := optimal_fixed_point_exists (by omega : 2 ≤ k) h
    have hn := (hmin Q).trans_lt hQ
    exact (hm R (negative_fixed_small (by omega) hl hd.1 hd.2 h.le R hR hn)).trans_lt hn
  · rw [he]
    exact fun hn => ⟨P,hn⟩

theorem locate (hk : 10000 ≤ k) (hl : 128 ≤ log k)
    (h₁ : 0 < score k (left k)) (h₂ : score k (right k) < 0) :
    threshold k ∈ Ioo (left k) (right k) ∧ score k (threshold k) = 0 ∧
      ∀ x ∈ Icc (left k) (right k), score k x = 0 → x = threshold k := by
  obtain ⟨ha,hab⟩ := endpoints hk
  refine identify ha hab (score_cont hk) (score_decreases hk) h₁ h₂ ?_
    (fun _ hd => test_criterion hk hl hd)
  intro x hx hx'
  apply no_earlier_negative (by omega) hx hx'
  intro P
  exact le_of_not_gt fun h => h₁.le.not_gt
    ((test_criterion hk hl (left_mem_Icc.mpr hab)).mp ⟨P,h⟩)
end Response.ER
