module

public import RemovalTerminalLawEarlyTrackingBFLRoleDriftAssembly
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open scoped BigOperators

/-- The average over a rooted role is an appended count up to injectivity
loss, and multiplying by the true full/base ratio preserves that error. -/
theorem bflRole_terminal_with_append
    (R W B A κ C E : ℝ) (hB : 0<B)
    (hR : |R-C*W/B|≤E) (hA : |C-A|≤κ) :
    |R-((A/B)*W)|≤E+κ*|W|/B := by
  have he : R-(A/B)*W=(R-C*W/B)+((C-A)*W)/B := by ring
  rw [he]
  calc
    _ ≤ |R-C*W/B|+|(C-A)*W/B| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_div,abs_mul,abs_of_pos hB]
      exact add_le_add hR (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (abs_nonneg W)) hB.le)

theorem bflRole_append_feedback_identity (A κ B W : ℝ) (hB : B≠0) :
    (A/B)*W-κ*W=(W/B)*(A-κ*B) := by field_simp [hB]

theorem bflRole_append_feedback_bound
    (R W B A κ C L E : ℝ) (hB : 0<B)
    (hR : |R-C*W/B|≤E) (hA : |C-A|≤L) :
    |R-κ*W-(W/B)*(A-κ*B)|≤E+L*|W|/B := by
  have he : R-κ*W-(W/B)*(A-κ*B)=R-(A/B)*W := by
    rw [←bflRole_append_feedback_identity A κ B W hB.ne']
    ring
  rw [he]
  exact bflRole_terminal_with_append R W B A L C E hB hR hA

theorem bflRole_terminal_companion_self
    (R W B q C E : ℝ) (hB : 0<B) (hW : 0≤W)
    (hR : |R-C*W/B|≤E) (hA : |C-W|≤E) :
    |R-q*W-(W/B)*(W-q*B)|≤E+E*W/B := by
  simpa only [abs_of_nonneg hW] using bflRole_append_feedback_bound R W B W q C E E hB hR hA

/-- Two-sided critical strip after subtracting the actual moving barrier;
signed self-feedback has favorable sign on either boundary. -/
theorem bflRole_criticalStrip_drift
    (e w x loss rate sgn f err : ℝ)
    (he : 0<e) (hr : 0≤rate) (hl : 0≤loss)
    (hb : (1-1/(4*e))*w≤|x|)
    (hd : sgn*f ≤ rate*(-e*|x|-loss+err)) :
    sgn*f+rate*(e-1)*w ≤ rate*(-3*w/4+err) := by
  have hX : (e-1/4)*w≤e*|x| := by
    have hh := mul_le_mul_of_nonneg_left hb he.le
    convert hh using 1
    field_simp [he.ne']

  nlinarith only [hd,mul_le_mul_of_nonneg_left hX hr,mul_nonneg hr hl]

end JSP960.RemovalTerminalLaw
