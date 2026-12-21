module

public import BookJointSurvivalSumCodes
public import BookJointSurvivalRelativeRaw
@[expose] public section

/-! Relative form on the natural nominal-density scale. The cap and
initial overshoot need not hide their prefix-only prefactors, and the
global raw witness count is independent of the seed cardinality. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open scoped BigOperators

theorem normalized_code_ledger (n r a D B N : ℕ)
    {P C p d eta : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hd : 0 < d) (he : 0 ≤ eta)
    (hMain : P ≤
      C*p^r*((1+eta)*benchmark d 1)^r +
      (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) +
      (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) +
      C*p^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
      C*p^r*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ))) :
    let q := benchmark d 1
    let L := 1+2*d
    let X := p*normalExtraFactor n r a D p d eta*L^(2*a+12)
    let Y := p*capExtraFactor n r a D p d eta*L
    let Z := p*(2*(r:ℝ))^2*L
    let R := ((N:ℝ)*(3*(B:ℝ))^D)/((D.factorial:ℝ)*q^r)
    X < 1 →
    P ≤ C*(p*q)^r*((1+eta)^r*(1+X/(1-X))+
      (r+1:ℝ)*(n*p^2)*Y^(r+1)+Z^(r+1)+R) := by
  classical
  intro q L X Y Z R hX
  have hq : 0 < q := benchmark_pos hd.le (by norm_num)
  have hL : 1 ≤ L := by unfold L; linarith
  have hqL : 1 ≤ q*L := benchmark_recip_le hd.le
  have hNB : 0 ≤ normalExtraFactor n r a D p d eta := by
    have ht : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
    unfold normalExtraFactor
    positivity
  have hCB : 0 ≤ capExtraFactor n r a D p d eta := by
    have ht : 0 ≤ codeWidth r a D := by unfold codeWidth; positivity
    unfold capExtraFactor
    positivity
  have hN := normal_code_sum_upper n r a D hC hp hd he
  have hCb := capped_code_sum_upper n r a D hC hp hd (eta := eta)
  have h1 : (∑ z : NormalID n r a D, (C*p^normalSize z)*normalPrice d eta z) ≤
      C*(p*q)^r*(1+eta)^r*(X/(1-X)) := by
    refine hN.trans ?_
    have hEach (j : Fin r) : C*p^(r+(j.val+1))*
      (normalExtraFactor n r a D p d eta)^(j.val+1) *
      ((1+eta)*q)^(r-(2*a+12)*(j.val+1)) ≤
        C*(p*q)^r*(1+eta)^r*X^(j.val+1) := by
      have hh := completed_branch_normalized hp hq.le hL hqL hNB he r (2*a+12) (j.val+1)
      rw [mul_comm ((1+eta)) q]
      simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left hh hC
    calc
      _ ≤ ∑ j : Fin r,C*(p*q)^r*(1+eta)^r*X^(j.val+1) :=
        Finset.sum_le_sum (fun j _ => hEach j)
      _ ≤ _ := by
        rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun j : ℕ => X^(j+1))]
        have hX₀ : 0 ≤ X := by unfold X; positivity
        exact mul_le_mul_of_nonneg_left (sum_extra_le hX₀ hX r) (by positivity)
  have noRoots (b : ℝ) (hb : 0 ≤ b) :
      p^(r+(r+1))*b^(r+1) ≤ (p*q)^r*(p*b*L)^(r+1) := by
    have hh := completed_branch_normalized hp hq.le hL hqL hb (show (0:ℝ) ≤ 0 from le_rfl) r 1 (r+1)
    simpa [show r-1*(r+1)=0 by omega] using hh
  have h2 : (∑ z : CappedID n r a D (r+1), (C*p^cappedSize z)*cappedPrice d eta z) ≤
      C*(p*q)^r*((r+1:ℝ)*(n*p^2)*Y^(r+1)) := by
    refine hCb.trans ?_
    have hh := mul_le_mul_of_nonneg_left (noRoots _ hCB)
      (show 0 ≤ (r+1:ℝ)*(n*p^2)*C by positivity)
    unfold Y
    convert hh using 1 <;> ring
  have h3 : C*p^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) ≤ C*(p*q)^r*Z^(r+1) := by
    rw [pow_mul]
    unfold Z
    simpa only [← mul_assoc] using mul_le_mul_of_nonneg_left (noRoots ((2*(r:ℝ))^2) (sq_nonneg _)) hC
  have h4 : C*p^r*((N:ℝ)*(3*(B:ℝ))^D/(D.factorial:ℝ)) = C*(p*q)^r*R := by
    unfold R
    rw [mul_pow]
    have hF : (D.factorial:ℝ) ≠ 0 := by positivity
    have hqr : q^r ≠ 0 := pow_ne_zero _ hq.ne'
    field_simp
    ring
  have hZ : C*p^r*((1+eta)*q)^r = C*(p*q)^r*(1+eta)^r := by
    simp only [mul_pow]; ring
  refine hMain.trans ((add_le_add (add_le_add (add_le_add
    (add_le_add (le_of_eq hZ) h1) h2) h3) (le_of_eq h4)).trans_eq ?_)
  ring

end JSP960.BookJointSurvival.Timeline

