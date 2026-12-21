module

public import TrueFourCycleSignedPairExact
@[expose] public section

/-! Deterministic use of signed row energy. A maximum-degree bound
alone cannot replace the quadratic row energy at this scale. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity.SameM
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def signedTriTrace (B : V → V → ℝ) : ℝ :=
  ∑ a,∑ b,∑ c,B a b*B b c*B c a

omit [DecidableEq V] in
theorem signed_sum_square_le_row (B : V → V → ℝ) (R : ℝ)
    (hEntry : ∀ a b, |B a b| ≤ 1) (hRow : ∀ a, ∑ b,|B a b| ≤ R) (a : V) :
    (∑ b,(B a b)^2) ≤ R := by
  apply (Finset.sum_le_sum fun b _ => ?_).trans (hRow a)
  have h := hEntry a b
  rw [←sq_abs]
  nlinarith only [mul_nonneg (abs_nonneg (B a b)) (sub_nonneg.mpr h)]

omit [DecidableEq V] in
theorem signed_row_quadratic_budget (B : V → V → ℝ) (R : ℝ)
    (hSym : ∀ a b,B a b=B b a) (hRow : ∀ a,∑ b,|B a b|≤R) :
    |∑ a,∑ b,signedRows B a*B a b*signedRows B b| ≤ R*signedRowEnergy B := by
  let X := signedRows B
  have hp (a b : V) : |X a * B a b * X b| ≤
      (|B a b| *(X a)^2+|B a b| *(X b)^2)/2 := by
    have hx : 2*|X a| *|X b| ≤ (X a)^2+(X b)^2 := by
      rw [←sq_abs (X a),←sq_abs (X b)]
      nlinarith only [sq_nonneg (|X a| -|X b|)]
    have hx' := mul_le_mul_of_nonneg_left hx (abs_nonneg (B a b))
    rw [abs_mul,abs_mul]
    linarith only [show
      |B a b| *(2*|X a| *|X b|)=2*(|X a| *|B a b| *|X b|) by ring,
      show |B a b| *((X a)^2+(X b)^2)=(|B a b| *(X a)^2+|B a b| *(X b)^2) by ring,
      hx']
  have he (a b : V) : |B a b| =|B b a| := congrArg abs (hSym a b)
  have hswap :
      (∑ a,∑ b,|B a b| *(X b)^2)=(∑ a,∑ b,|B a b| *(X a)^2) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [he b a]
  change |∑ a,∑ b,X a*B a b*X b| ≤ _
  calc
    _ ≤ ∑ a,∑ b,|X a*B a b*X b| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ a,∑ b,(|B a b| *(X a)^2+|B a b| *(X b)^2)/2 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp a b
    _ = ∑ a, (∑ b,|B a b|)*(X a)^2 := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hswap]
      simp_rw [←Finset.sum_mul]
      ring
    _ ≤ _ := by
      unfold signedRowEnergy
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hRow a) (sq_nonneg _)

theorem signed_shift_path_budget (B : V → V → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (h0 : ∀ a,B a a=0) (hS : ∀ a b,B a b=B b a)
    (hEntry : ∀ a b, |B a b| ≤ 1) (hRow : ∀ a,∑ b,|B a b|≤R) :
    2*|signedShiftPath B| ≤ R*signedRowEnergy B +
      (Fintype.card V:ℝ)*(2*R^2+R)+|signedTriTrace B| := by
  have hx (a : V) : |signedRows B a|≤R :=
    (Finset.abs_sum_le_sum_abs _ _).trans (hRow a)
  have hs (a : V) : (∑ b,(B a b)^2)≤R :=
    signed_sum_square_le_row B R hEntry hRow a
  have hBack : |∑ a,signedRows B a*(∑ b,B a b^2)| ≤
      (Fintype.card V:ℝ)*R^2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hp (a : V) : |signedRows B a*(∑ b,B a b^2)| ≤ R^2 := by
      rw [abs_mul,abs_of_nonneg (Finset.sum_nonneg fun b _ => sq_nonneg (B a b)),pow_two]
      exact mul_le_mul (hx a) (hs a) (Finset.sum_nonneg fun b _ => sq_nonneg (B a b)) hR
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset V)) => hp a)
  have hCube : |∑ a,∑ b,B a b^3|≤(Fintype.card V:ℝ)*R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hp (a : V) : |∑ b,B a b^3| ≤ R := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (hRow a))
      intro b _
      rw [abs_pow]
      have hz := abs_nonneg (B a b)
      have hsq : |B a b| ^ 2 ≤ 1 := pow_le_one₀ hz (hEntry a b)
      calc
        _ = |B a b| ^ 2 * |B a b| := by ring
        _ ≤ 1 * |B a b| := mul_le_mul_of_nonneg_right hsq hz
        _ = _ := one_mul _
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset V)) => hp a)
  let A := ∑ a,∑ b,signedRows B a*B a b*signedRows B b
  let T := ∑ a,signedRows B a*(∑ b,B a b^2)
  let C := ∑ a,∑ b,B a b^3
  have he : 2*signedShiftPath B = A-2*T+C-signedTriTrace B := signed_shift_path_exact B h0 hS
  rw [show 2*|signedShiftPath B|=|2*signedShiftPath B| by rw [abs_mul]; norm_num,he]
  have hBc : |2*T| ≤ 2*((Fintype.card V:ℝ)*R^2) := by
    rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hBack (by norm_num)
  have hb := (abs_sub (A-2*T+C) (signedTriTrace B)).trans
    (add_le_add ((abs_add_le (A-2*T) C).trans (add_le_add
      ((abs_sub A (2*T)).trans (add_le_add (signed_row_quadratic_budget B R hS hRow) hBc))
      hCube)) le_rfl)
  exact hb.trans_eq (by ring)

theorem signed_shift_pair_budget (B : V → V → ℝ) (R : ℝ)
    (h0 : ∀ a,B a a=0) (hS : ∀ a b,B a b=B b a) (hTot : ∑ a,signedRows B a=0)
    (hEntry : ∀ a b, |B a b| ≤ 1) (hRow : ∀ a,∑ b,|B a b|≤R) :
    2*|signedShiftPair B| ≤
      ((Fintype.card V:ℝ)+5)*signedRowEnergy B+
      ((Fintype.card V:ℝ)+4)*(Fintype.card V:ℝ)*R := by
  have he : signedEntryEnergy B ≤ (Fintype.card V:ℝ)*R := by
    unfold signedEntryEnergy
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
      (Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset V)) =>
        signed_sum_square_le_row B R hEntry hRow a)
  have hE : 0 ≤ signedEntryEnergy B := by
    unfold signedEntryEnergy
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : 0 ≤ signedRowEnergy B := by
    unfold signedRowEnergy
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := by positivity
  change _ ≤ (n+5)*signedRowEnergy B+(n+4)*n*R
  rw [←abs_of_nonneg (show (0:ℝ)≤2 by norm_num),←abs_mul,signed_shift_pair_exact B h0 hS hTot]
  change |(n-5)*signedRowEnergy B-(n-4)*signedEntryEnergy B| ≤ _
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hD,abs_of_nonneg hE]
  have hp (a : ℝ) (ha : 0 ≤ a) : |n-a| ≤ n+a := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith only [mul_le_mul_of_nonneg_right (hp 5 (by norm_num)) hD,
    mul_le_mul (hp 4 (by norm_num)) he hE (by linarith : 0 ≤ n+4),
    show (n+4)*(n*R)=(n+4)*n*R by ring]

end
end JSP960.TrueFourCycle

