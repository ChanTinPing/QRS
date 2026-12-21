module

public import RemovalTerminalLawEarlyTrackingBFLRoleClosure
@[expose] public section

namespace JSP960.RemovalTerminalLaw

/-- BFL ladder-error weights, indexed by word length and escape count. -/
noncomputable def bflSignedWeight (M ℓ C : ℕ) : ℝ :=
  3^(3*M-ℓ-(M-1)*C)

theorem bflSignedWeight_extend (M ℓ C : ℕ)
    (h : ℓ+1+(M-1)*C≤3*M) :
    3*bflSignedWeight M (ℓ+1) C=bflSignedWeight M ℓ C := by
  unfold bflSignedWeight
  rw [show 3*M-ℓ-(M-1)*C = (3*M-(ℓ+1)-(M-1)*C)+1 by omega,pow_succ,mul_comm]

theorem bflSignedWeight_side (M ℓ C : ℕ) (hM : 1≤M) (hℓ : M≤ℓ)
    (h : ℓ+1+(M-1)*C≤3*M) :
    3*bflSignedWeight M (ℓ-M+2) (C+1)=bflSignedWeight M ℓ C := by
  have he : 3*M-(ℓ-M+2)-(M-1)*(C+1) = 3*M-(ℓ+1)-(M-1)*C := by
    rw [Nat.mul_succ]
    omega
  unfold bflSignedWeight
  rw [he]
  exact bflSignedWeight_extend M ℓ C h

/-- Two feedback terms of at most one third of the barrier leave a strict
inward drift. This retains separate signed remainder and feedback slack. -/
theorem bflSignedRole_barrier (w cost drift first second err η : ℝ)
    (hc : 0≤cost)
    (h1 : first≤(1+η)*w/3) (h2 : second≤(1+η)*w/3)
    (hd : drift≤cost*(-3*w/4+first+second+err)) :
    drift≤cost*(-w/12+(2*η/3)*w+err) := by
  apply hd.trans
  apply mul_le_mul_of_nonneg_left _ hc
  linarith only [h1,h2]

end JSP960.RemovalTerminalLaw
