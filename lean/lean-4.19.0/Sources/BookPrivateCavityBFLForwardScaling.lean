import BookPrivateCavityBFLForwardHost
import BookPrivateCavityBFLForwardSideBalance

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

def realChoiceFactor (d c : ℝ) : LadderLetter → ℝ
  | .escape => d
  | .zero | .one => c

theorem real_choice_product (w : List LadderLetter) (d c : ℝ) :
    (w.map (realChoiceFactor d c)).prod =
      d^(escapeCount w) * c^(w.length-escapeCount w) := by
  have hle (v : List LadderLetter) : escapeCount v ≤ v.length := List.length_filter_le ..
  induction w with
  | nil => simp [escapeCount]
  | cons l w ih =>
    have h := hle w
    have hE : w.length+1-escapeCount w = (w.length-escapeCount w)+1 := by omega
    have hF : w.length+1-(escapeCount w+1) = w.length-escapeCount w := by omega
    rw [List.map_cons,List.prod_cons,ih]
    cases l
    · change d*(d^escapeCount w*c^(w.length-escapeCount w)) =
        d^(escapeCount w+1)*c^(w.length+1-(escapeCount w+1))
      rw [hF,pow_succ]
      ring
    · change c*(d^escapeCount w*c^(w.length-escapeCount w)) =
        d^escapeCount w*c^(w.length+1-escapeCount w)
      rw [hE,pow_succ]
      ring
    · change c*(d^escapeCount w*c^(w.length-escapeCount w)) =
        d^escapeCount w*c^(w.length+1-escapeCount w)
      rw [hE,pow_succ]
      ring

theorem real_choice_density_scale (w : List LadderLetter) (N p : ℝ) :
    (w.map (realChoiceFactor (N*p) (N*p^2))).prod =
      N^w.length * p^((w.map LadderLetter.edgeCount).sum) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.map_cons,List.prod_cons,ih]
    cases l <;> simp [realChoiceFactor,LadderLetter.edgeCount,pow_add,pow_succ] <;> ring

theorem real_choice_interval_product (w : List LadderLetter) (d c dL cL dU cU ε : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d) (hc : 0 ≤ c)
    (hLd : (1-ε)*d ≤ dL) (hLc : (1-ε)*c ≤ cL)
    (hUd : dU ≤ (1+ε)*d) (hUc : cU ≤ (1+ε)*c)
    (hUd0 : 0 ≤ dU) (hUc0 : 0 ≤ cU) :
    (1-ε)^w.length * (w.map (realChoiceFactor d c)).prod ≤
      (w.map (realChoiceFactor dL cL)).prod ∧
    (w.map (realChoiceFactor dU cU)).prod ≤
      (1+ε)^w.length * (w.map (realChoiceFactor d c)).prod := by
  have hLd0 := (mul_nonneg (sub_nonneg.mpr hε1) hd).trans hLd
  have hLc0 := (mul_nonneg (sub_nonneg.mpr hε1) hc).trans hLc
  have hP {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (w : List LadderLetter) :
      0 ≤ (w.map (realChoiceFactor d c)).prod := by
    rw [real_choice_product]
    positivity
  have hX (l : LadderLetter) :
      (1-ε)*realChoiceFactor d c l ≤ realChoiceFactor dL cL l ∧
      realChoiceFactor dU cU l ≤ (1+ε)*realChoiceFactor d c l ∧
      0 ≤ realChoiceFactor d c l ∧ 0 ≤ realChoiceFactor dL cL l ∧
      0 ≤ realChoiceFactor dU cU l := by
    cases l
    · exact ⟨hLd,hUd,hd,hLd0,hUd0⟩
    · exact ⟨hLc,hUc,hc,hLc0,hUc0⟩
    · exact ⟨hLc,hUc,hc,hLc0,hUc0⟩
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨hl,hu,hN,hL0,hU0⟩ := hX l
    have hP₁ := hP hd hc w
    have h₁ := mul_le_mul hl ih.1 (mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1) _) hP₁) hL0
    have h₂ := mul_le_mul hu ih.2 (hP hUd0 hUc0 w) (mul_nonneg (by linarith) hN)
    constructor
    · convert h₁ using 1; simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
      ring
    · convert h₂ using 1; simp only [List.length_cons,List.map_cons,List.prod_cons,pow_succ]
      ring

theorem side_core_scale_at_BFL_cutoff (M : ℕ) (hM : 3 ≤ M) {N p : ℝ}
    (hN : 1 ≤ N) (hp : N^(- (1/2:ℝ)+1/(M:ℝ)) ≤ p) :
    N^(7/6:ℝ) ≤ N^(M-1) * p^(2*M-1) := by
  have hNp : 0 < N := by linarith
  have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : (0:ℝ) < M := by linarith
  have hp' : 0 ≤ N^(- (1/2:ℝ)+1/(M:ℝ)) := Real.rpow_nonneg hNp.le _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp' hp _) (by positivity))
  rw [← Real.rpow_natCast,← Real.rpow_natCast (N^_),← Real.rpow_mul hNp.le,← Real.rpow_add hNp]
  have hm₁ : ((M-1:ℕ):ℝ)=(M:ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ M by omega),Nat.cast_one]
  have hm₂ : ((2*M-1:ℕ):ℝ)=2*(M:ℝ)-1 := by rw [Nat.cast_sub (show 1 ≤ 2*M by omega),Nat.cast_mul]; norm_num
  rw [hm₁,hm₂]
  have he : (M:ℝ)-1+(-(1/2:ℝ)+1/(M:ℝ))*(2*(M:ℝ)-1) = 3/2-1/(M:ℝ) := by
    field_simp [hm0.ne']
    ring
  rw [he]
  apply Real.rpow_le_rpow_of_exponent_le hN
  have h3 : (1:ℝ)/(M:ℝ) ≤ 1/3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm
  linarith

end JSP960.BookPrivateCavity

