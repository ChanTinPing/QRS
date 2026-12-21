module

public import BookPrivateCavityBFLForwardSidePinCharge
public import BookPrivateCavityBFLForwardSidePhysicalTail
public import BookPrivateCavityBFLForwardScaling
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def sidePhysicalScale (N j q : ℕ) (m₀ : ℝ) (n i : ℕ) : ℝ :=
  (N:ℝ)^(j+1)*((m₀-3*((min i n:ℕ):ℝ))/m₀)^q

theorem side_physical_scale_laws {N j q n : ℕ} {m₀ : ℝ}
    (hN : 0<N) (hm : 0<m₀-3*(n:ℝ)) :
    (∀ i, 0<sidePhysicalScale N j q m₀ n i) ∧
    (∀ i<n, sidePhysicalScale N j q m₀ n (i+1) =
      sidePhysicalScale N j q m₀ n i * (1-3/(m₀-3*(i:ℝ)))^q) := by
  have hN0 : (0:ℝ)<N := by exact_mod_cast hN
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hL (i : ℕ) (hi : i≤n) : 0<m₀-3*(i:ℝ) := by
    have hi' : (i:ℝ)≤n := by exact_mod_cast hi
    linarith only [hi',hm]
  refine ⟨fun i => mul_pos (pow_pos hN0 _) (pow_pos
    (div_pos (hL _ (Nat.min_le_right ..)) hm0) _), ?_⟩
  intro i hi
  unfold sidePhysicalScale
  rw [min_eq_left (show i+1≤n by omega), min_eq_left hi.le, mul_assoc,←mul_pow]
  congr 2
  push_cast
  field_simp [(hL i hi.le).ne',hm0.ne']
  ring

theorem side_physical_scale_budget {N j n M : ℕ} (F : ForwardSideFan j)
    (hM : 3≤M) (hSz : j+1=M-1) {m₀ : ℝ} (hN : (1:ℝ)≤N)
    (hm : 0<m₀-3*(n:ℝ)) (hp : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(n:ℝ))/m₀)
    (i : ℕ) (hi : i≤n) :
    1 ≤ (N:ℝ)^(-1/(M:ℝ))*sidePhysicalScale N j F.edges.card m₀ n i := by
  have hN0 : (0:ℝ)<N := by linarith
  have hm0 : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hm3 : (3:ℝ)≤M := by exact_mod_cast hM
  have hp' : (N:ℝ)^(-(1/2:ℝ)+1/(M:ℝ))≤(m₀-3*(i:ℝ))/m₀ := by
    have hi' : (i:ℝ)≤n := by exact_mod_cast hi
    exact hp.trans (div_le_div_of_nonneg_right (by linarith only [hi']) hm0.le)
  have hq : F.edges.card=2*M-1 := by have hh := F.card_edges; omega
  have h := side_core_scale_at_BFL_cutoff M hM hN hp'
  unfold sidePhysicalScale
  rw [min_eq_left hi,hSz,hq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN0.le _))
  rw [← Real.rpow_add hN0]
  refine (Real.rpow_zero (N:ℝ)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hN ?_)
  have hh := div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (show (0:ℝ)<3 by norm_num) hm3
  rw [neg_div]
  linarith

end JSP960.BookPrivateCavity

