module

-- Source only. Explicit room for genuinely subpower signed losses.
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

theorem adjacent_open_local_box_gram_numeric
    {N D c Q rho a b k Z : ℝ} (hN : 0<N) (hD : 0<D)
    (hc : 0≤c ∧ c≤1/Real.sqrt N) (hQ : 0≤Q ∧ Q*Real.sqrt D≤1)
    (hρ : 0≤rho) (ha : 0≤a ∧ a≤3*Real.sqrt N*Real.sqrt D)
    (hb : 0≤b ∧ b≤3*Real.sqrt N*Real.sqrt D) (hk : 0≤k ∧ k≤2*D)
    (h : Z≤(Q*rho)*(c*(a+b)+2*(2*Q)*k)) :
    Z≤14*rho := by
  have hS := Real.sqrt_pos.mpr hD
  have hR := Real.sqrt_pos.mpr hN
  have h₁ : c*(a+b)≤6*Real.sqrt D := by
    have hh := mul_le_mul hc.2 (add_le_add ha.2 hb.2) (add_nonneg ha.1 hb.1)
      (by positivity : 0≤1/Real.sqrt N)
    exact hh.trans_eq (by field_simp [hR.ne']; ring)
  have hQD : Q*D≤Real.sqrt D := by
    calc
      _ = (Q*Real.sqrt D)*Real.sqrt D := by rw [mul_assoc,Real.mul_self_sqrt hD.le]
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQ.2 hS.le
  have h₂ : 2*(2*Q)*k≤8*Real.sqrt D := by
    refine (mul_le_mul_of_nonneg_left hk.2 (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hQ.1) : 0≤2*(2*Q))).trans ?_
    nlinarith only [hQD]
  have hT : c*(a+b)+2*(2*Q)*k≤14*Real.sqrt D := by
    linarith only [h₁,h₂]
  calc
    Z≤(Q*rho)*(14*Real.sqrt D) := h.trans (mul_le_mul_of_nonneg_left hT (mul_nonneg hQ.1 hρ))
    _ = (14*rho)*(Q*Real.sqrt D) := by ring
    _ ≤ _ := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hQ.2 (mul_nonneg (by norm_num : (0:ℝ)≤14) hρ)

/-- D≥n^{2η}, the local box is D^{-1/4}, and the signed grouped
total may lose n^δ with δ≤η/4. This is a fixed polynomial gain, and
absorbs any fixed polylogarithm after shrinking δ. -/
theorem adjacent_open_local_box_power {N D eta delta C W Z : ℝ}
    (hn : 1≤N) (_hD : 0<D) (_hEta : 0<eta)
    (hDelta : delta≤eta/4) (hCD : N^(2*eta)≤D) (hC : 0≤C)
    (hW : 0≤W ∧ W≤C*N^((3/2:ℝ)+delta))
    (hZ : Z≤14*D^(-(1/4):ℝ)*W) :
    Z≤14*C*N^((3/2:ℝ)-eta/4) := by
  have hN : 0<N := zero_lt_one.trans_le hn
  have hR : D^(-(1/4):ℝ)≤N^(-eta/2) := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hN _) hCD (by norm_num : (-(1/4):ℝ)≤0)
    rw [←Real.rpow_mul hN.le,show (2*eta)*(-(1/4):ℝ)=-eta/2 by ring] at h
    exact h
  calc
    Z≤(14*N^(-eta/2))*(C*N^((3/2:ℝ)+delta)) := hZ.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hR (by norm_num)) hW.2 hW.1 (by positivity))
    _ = 14*C*N^((3/2:ℝ)+delta-eta/2) := by
      rw [show (3/2:ℝ)+delta-eta/2=-eta/2+((3/2:ℝ)+delta) by ring,Real.rpow_add hN (-eta/2) ((3/2:ℝ)+delta)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn
      (by linarith only [hDelta,_hEta])) (by positivity)

#print axioms adjacent_open_local_box_gram_numeric
#print axioms adjacent_open_local_box_power
end
end JSP960.TrueFourCycle
