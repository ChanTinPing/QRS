module

public import Response.Regular.DotRegularLowStirling
public import Response.Regular.DotRegularLowKL
@[expose] public section

noncomputable section
open Real
namespace Response.Regular.LowDegree

def socketExponent (x : ℝ) := (x/2)*log x - x/2

theorem evenPairScale_exp (m : ℕ) :
    evenPairScale m = exp (socketExponent ((2*m : ℕ) : ℝ)) := by
  by_cases h : m = 0
  · subst m
    simp [evenPairScale,socketExponent]
  · have hm : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have hx : 0 < ((2*m : ℕ) : ℝ) := by push_cast; positivity
    unfold evenPairScale socketExponent
    rw [← Real.exp_log (div_pos hx (exp_pos _)), ← Real.exp_natCast_mul,Real.log_div hx.ne' (exp_pos _).ne',
      Real.log_exp]
    congr 1
    push_cast
    ring

theorem evenPairCount_exp_uniform :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
      ∀ m : ℕ, lo * exp (socketExponent ((2*m : ℕ) : ℝ)) ≤ evenPairCount m ∧
        evenPairCount m ≤ hi * exp (socketExponent ((2*m : ℕ) : ℝ)) := by
  obtain ⟨lo,hi,hl,hh,h⟩ := evenPairCount_uniform
  exact ⟨lo,hi,hl,hh,fun m => by simpa only [evenPairScale_exp] using h m⟩

def degreeTwoRate (D n j : ℝ) :=
  socketExponent j + 2*socketExponent (2*n-j) + socketExponent ((D-4)*n+j) +
  socketExponent (D*n) - 2*socketExponent (2*n) - 2*socketExponent ((D-2)*n)


theorem exponent_scale {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    socketExponent (b*x) =
      (b*x/2)*log b + b*(x*log x)/2 - b*x/2 := by
  unfold socketExponent
  rcases hx.eq_or_lt with h | h
  · subst x
    simp
  · rw [Real.log_mul hb.ne' h.ne']
    ring

theorem exponent_split {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    socketExponent (b*x) + socketExponent (b*(1-x)) - socketExponent b =
      (b/2)*(x*log x+(1-x)*log (1-x)) := by
  rw [exponent_scale hb hx,exponent_scale hb (sub_nonneg.mpr hx1)]
  unfold socketExponent
  ring

theorem degreeTwoRate_kl {D n j : ℝ} (hD : 4 < D) (hn : 0 < n)
    (hj : 0 ≤ j) (hj1 : j ≤ 2*n) :
    degreeTwoRate D n j =
      n * (berKL (j/(2*n)) (2/D) +
        berKL ((2/(D-2))*(1-j/(2*n))) (2/D)/(2/(D-2))) := by
  let b := 2*n
  let c := (D-2)*n
  let p := 2/D
  let z := j/b
  let w := (2/(D-2))*(1-z)
  have hb : 0 < b := mul_pos (by norm_num) hn
  have hd2 : 0 < D-2 := by linarith
  have hd0 : 0 < D := by linarith
  have hc : 0 < c := mul_pos hd2 hn
  have ht : 0 < D*n := mul_pos hd0 hn
  have bz : b*z = j := by dsimp [z]; field_simp [hb.ne']
  have bp : D*n*p = b := by dsimp [p,b]; field_simp [hd0.ne']
  have cp : D*n*(1-p) = c := by dsimp [p,c]; field_simp [hd0.ne']
  have mix : c*w = b*(1-z) := by dsimp [c,w,b]; field_simp [hd2.ne']
  have cw : c*(1-w) = (D-4)*n+j := by nlinarith [bz,mix]
  have zz : 0 ≤ z := div_nonneg hj hb.le
  have z1 : z ≤ 1 := (div_le_iff₀ hb).2 (by simpa [b] using hj1)
  have ww : 0 ≤ w := mul_nonneg (div_nonneg (by norm_num) hd2.le) (sub_nonneg.mpr z1)
  have w1 : w ≤ 1 := by
    calc
      w ≤ (2/(D-2))*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by rw [mul_one,div_le_iff₀ hd2]; linarith
  have pp : 0 ≤ p := div_nonneg (by norm_num) hd0.le
  have p1 : p ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
  have f1 := exponent_split hb zz z1
  have f2 := exponent_split hc ww w1
  have f3 := exponent_split ht pp p1
  rw [bz] at f1
  rw [mix,cw] at f2
  rw [bp,cp] at f3
  have eb : b/2 = n := by dsimp [b]; ring
  have ec : c/2 = n/(2/(D-2)) := by dsimp [c]; field_simp [hd2.ne']
  change degreeTwoRate D n j = n * (berKL z p + berKL w p/(2/(D-2)))
  have q : degreeTwoRate D n j =
      (socketExponent j + socketExponent (b*(1-z)) - socketExponent b) +
      (socketExponent (b*(1-z)) + socketExponent ((D-4)*n+j) - socketExponent c) -
      (socketExponent b + socketExponent c - socketExponent (D*n)) := by
    have hz' : b*(1-z) = 2*n-j := by rw [mul_sub,mul_one,bz]
    rw [hz']
    unfold degreeTwoRate
    unfold b c
    ring
  rw [q,f1,f2,f3]
  have rhs : n*(berKL z p+berKL w p/(2/(D-2))) =
      (b/2)*berKL z p + (c/2)*berKL w p := by
    rw [eb,ec]
    ring
  rw [rhs]
  unfold berKL klTerm
  have bk : b*z/2 + c*w/2 = D*n*p/2 := by rw [bp, mix]; ring
  have ck : b*(1-z)/2 + c*(1-w)/2 = D*n*(1-p)/2 := by rw [cp,mix.symm]; ring
  linear_combination (log p)*bk + (log (1-p))*ck


def pairRatio (mA mB mC mT mBlue mRed : ℕ) : ℝ :=
  (evenPairCount mA * evenPairCount mB^2 * evenPairCount mC * evenPairCount mT) /
    (evenPairCount mBlue^2 * evenPairCount mRed^2)

theorem pairing_exp_ratio_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ mA mB mC mT mBlue mRed : ℕ,
      pairRatio mA mB mC mT mBlue mRed ≤ C * exp
        (socketExponent ((2*mA : ℕ) : ℝ) + 2*socketExponent ((2*mB : ℕ) : ℝ) +
         socketExponent ((2*mC : ℕ) : ℝ) + socketExponent ((2*mT : ℕ) : ℝ) -
         2*socketExponent ((2*mBlue : ℕ) : ℝ) - 2*socketExponent ((2*mRed : ℕ) : ℝ)) := by
  obtain ⟨lo,hi,hlo,hhi,b⟩ := evenPairCount_exp_uniform
  let X (m : ℕ) := exp (socketExponent ((2*m : ℕ) : ℝ))
  have xp (m : ℕ) : 0 < X m := exp_pos _
  have ep (m : ℕ) : 0 < evenPairCount m := (mul_pos hlo (xp m)).trans_le (b m).1
  refine ⟨hi^5/lo^4,by positivity,?_⟩
  intro A B C T P Q
  have top :
      evenPairCount A * evenPairCount B^2 * evenPairCount C * evenPairCount T ≤
        (hi*X A)*(hi*X B)^2*(hi*X C)*(hi*X T) := by
    gcongr <;> first | exact (b _).2 | exact (ep _).le
  have bot :
      (lo*X P)^2*(lo*X Q)^2 ≤ evenPairCount P^2 * evenPairCount Q^2 := by
    gcongr
    · exact (b P).1
    · exact (b Q).1
  unfold pairRatio
  refine (div_le_div₀ (by positivity) top (by positivity) bot).trans_eq ?_
  unfold X
  rw [Real.exp_sub,Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_add]
  simp only [two_mul,Real.exp_add]
  field_simp

theorem actual_pairing_exp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (D n j : ℝ) (mA mB mC mT mBlue mRed : ℕ),
      4 < D → 0 < n → 0 ≤ j → j ≤ 2*n →
      ((2*mA : ℕ) : ℝ) = j → ((2*mB : ℕ) : ℝ) = 2*n-j →
      ((2*mC : ℕ) : ℝ) = (D-4)*n+j → ((2*mT : ℕ) : ℝ) = D*n →
      ((2*mBlue : ℕ) : ℝ) = 2*n → ((2*mRed : ℕ) : ℝ) = (D-2)*n →
      pairRatio mA mB mC mT mBlue mRed ≤
        C * exp (n * (2 - ((2/(D-2))*(1-(2/(D-2)))^2*(2/D)*(1-2/D)/4)) *
          berKL (j/(2*n)) (2/D)) := by
  obtain ⟨C,hC,h⟩ := pairing_exp_ratio_uniform
  refine ⟨C,hC,?_⟩
  intro D n j A B Z T P Q hD hn hj hj1 hA hB hZ hT hP hQ
  have hh := h A B Z T P Q
  rw [hA,hB,hZ,hT,hP,hQ] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ((exp_le_exp).2 ?_) hC.le)
  change degreeTwoRate D n j ≤ _
  rw [degreeTwoRate_kl hD hn hj hj1]
  have hd : 0 < D := by linarith
  have hd2 : 0 < D-2 := by linarith
  have hp : 0 < 2/D := by positivity
  have hp1 : 2/D < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have hs : 0 < 2/(D-2) := by positivity
  have hs1 : 2/(D-2) < 1 := (div_lt_iff₀ hd2).2 (by linarith)
  have hz : 0 ≤ j/(2*n) := by positivity
  have hz1 : j/(2*n) ≤ 1 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have e : (2/(D-2))*(1-2/D) = 2/D := by field_simp [hd.ne',hd2.ne']
  have bb := berKL_thinning_strict hz hz1 hp hp1 hs hs1
  rw [e] at bb
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left bb hn.le

#print axioms actual_pairing_exp_bound
end Response.Regular.LowDegree