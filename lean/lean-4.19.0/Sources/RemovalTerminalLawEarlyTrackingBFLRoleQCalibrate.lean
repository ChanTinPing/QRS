module

public import RemovalTerminalLawEarlyTrackingTriangleGuard
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- When the normalised triangle count is accurate, the actual hazard
normalisation κ=3Q/m inherits the stronger relative accuracy. -/
theorem bflRole_κ_from_normalized_Q (m₀ p Q D ε : ℝ)
    (hm : 0<m₀) (hp : 0<p) (h : |Q/p^3-m₀*D/3|≤ε*(m₀*D/3)) :
    |3*Q/(m₀*p)-D*p^2|≤ε*D*p^2 := by
  have hEq : 3*Q/(m₀*p)-D*p^2 =
      (3*p^2/m₀)*(Q/p^3-m₀*D/3) := by
    field_simp [hm.ne',hp.ne']

  rw [hEq,abs_mul,abs_of_nonneg (by positivity : 0≤3*p^2/m₀)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp [hm.ne']


theorem bflRole_κ_correct_initial_rounding (N p Q m₀ ε : ℝ)
    (hN : 2≤N) (hm : 0<m₀) (hp : 0<p) (hε : 0≤ε)
    (h : |Q/p^3-m₀*(N-2)/3|≤ε*(m₀*(N-2)/3)) :
    |3*Q/(m₀*p)-N*p^2|≤(ε+2/N)*N*p^2 := by
  have h1 := bflRole_κ_from_normalized_Q m₀ p Q (N-2) ε hm hp h
  rw [show 3*Q/(m₀*p)-N*p^2=(3*Q/(m₀*p)-(N-2)*p^2)-2*p^2 by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0≤2*p^2)]
  have h2 := mul_nonneg hε (sq_nonneg p)
  have hN' : N≠0 := by linarith only [hN]
  have hh : (ε+2/N)*N*p^2=ε*N*p^2+2*p^2 := by field_simp [hN']
  rw [hh]
  linarith only [h1,h2]

end JSP960.RemovalTerminalLaw
