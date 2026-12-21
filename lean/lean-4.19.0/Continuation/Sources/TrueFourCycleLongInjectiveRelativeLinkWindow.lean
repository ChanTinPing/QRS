module

public import TrueFourCycleLongInjectiveRelativeFlatLinear
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Uniform caps only through J. The physical normalized adjacency is
not presumed to be a Markov matrix: its true row defect is paid. -/
theorem longInjective_nominal_link_window
    (K : Matrix I I ℝ) (h d ε δ ζ : ℝ) (hh : 0<h) (hd : 0<d)
    (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hζ : 0≤ζ) (hζ₁ : ζ≤1/2)
    (q J : ℕ) (hSmall : (J:ℝ)*ε≤1/2)
    (hK : ∀ x y,0≤K x y) (hK₀ : ∀ x y,K x y≤1/h)
    (hRow : ∀ x,|(∑ y,K x y)-1|≤ε)
    (hDeg : |(Fintype.card I:ℝ)-d|≤ζ*d)
    (hBase : ∀ x y,|(K^q) x y-(Fintype.card I:ℝ)⁻¹|≤δ*(Fintype.card I:ℝ)⁻¹)
    (hTotal : 2*(δ+4*(J:ℝ)*ε+ζ)≤1) :
    let err := 2*(δ+4*(J:ℝ)*ε+ζ)
    (∀ r>0,r≤J→∀ x y,(K^r) x y≤2/h) ∧
    (∀ r≥q,r≤J→∀ x y,(K^r) x y≤2/d) ∧
    ∀ r≥q,r≤J→∀ x y,|(K^r) x y-1/d|≤err/d := by
  intro err
  let c := (Fintype.card I:ℝ)
  have hC : d/2≤c := by
    have H := (abs_le.mp hDeg).1
    have hZ := mul_le_mul_of_nonneg_right hζ₁ hd.le
    linarith only [H,hZ]
  have hc : 0<c := by linarith
  have hCI : c⁻¹ ≤ 2/d := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hc hd).mpr
    linarith
  have hhyp : |c⁻¹-1/d|≤2*ζ/d := by
    rw [inv_eq_one_div,div_sub_div _ _ hc.ne' hd.ne',one_mul,mul_one,abs_div,
      abs_of_pos (mul_pos hc hd),abs_sub_comm]
    refine (div_le_div_of_nonneg_right hDeg (mul_nonneg hc.le hd.le)).trans ?_
    have H : ζ*d/(c*d)=ζ*c⁻¹ := by field_simp [hc.ne',hd.ne']; ring
    rw [H]
    exact (mul_le_mul_of_nonneg_left hCI hζ).trans_eq (by ring)
  have hPow (r : ℕ) (s t : I) : 0≤(K^r) s t := by
    induction r generalizing s t with
    | zero => simp [Matrix.one_apply,ite_nonneg]
    | succ r hr =>
      rw [pow_succ',Matrix.mul_apply]
      exact sum_nonneg (fun j _=>mul_nonneg (hK s j) (hr j t))
  have hSharp (r : ℕ) (hr : q≤r) (hrJ : r≤J) (s t : I) :
      |(K^r) s t-1/d|≤err/d := by
    let m := r-q
    have hm : m+q=r := by omega
    have hmJ : (m:ℝ)≤J := by exact_mod_cast (show m≤J by omega)
    have hM := mul_le_mul_of_nonneg_right hmJ hε
    have HS := longInjective_relative_flat_linear K hK hPow ε δ c⁻¹ hε hε₁ hδ hδ₁
      (inv_nonneg.mpr hc.le) hRow m q (hM.trans hSmall) hBase s t
    rw [hm] at HS
    rw [show (K^r) s t-1/d=((K^r) s t-c⁻¹)+(c⁻¹-1/d) by ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : δ+4*(m:ℝ)*ε≤δ+4*(J:ℝ)*ε := by linarith only [hM]
    have h0 : 0≤δ+4*(J:ℝ)*ε := by positivity
    have H := mul_le_mul h1 hCI (inv_nonneg.mpr hc.le) h0
    exact (add_le_add (HS.trans H) hhyp).trans_eq (by unfold err; ring)
  refine ⟨?_,?_,hSharp⟩
  · intro r hr hrJ s t
    let m := r-1
    have hm : m+1=r := by omega
    have hmJ : (m:ℝ)≤J := by exact_mod_cast (show m≤J by omega)
    have hM := mul_le_mul_of_nonneg_right hmJ hε
    have hTot := (longInjective_power_row_sandwich K hK ε hε hε₁ hRow m s).2.trans
      (longInjective_pow_positive_small ε hε m (hM.trans hSmall))
    rw [←hm,pow_succ,Matrix.mul_apply]
    calc
      _ ≤ ∑ j,(K^m) s j*(1/h) :=
        sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hK₀ j t) (hPow m s j))
      _ = (∑ j,(K^m) s j)/h := by rw [←sum_mul,one_div,←div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (hTot.trans (by linarith only [hM,hSmall])) hh.le
  · intro r hr hrJ s t
    have H := (abs_le.mp (hSharp r hr hrJ s t)).2
    have HP := div_le_div_of_nonneg_right hTotal hd.le
    change err≤1 at hTotal
    change err/d≤1/d at HP
    rw [show (2:ℝ)/d=1/d+1/d by ring]
    linarith only [H,HP]

end
end JSP960.TrueFourCycle
