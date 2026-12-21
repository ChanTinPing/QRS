module

public import CriticalQueryTrueResidualForestReferencePoincare
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section

def forestPolarizedCoefficient (m s : ℕ) (u : ℝ) : ℝ :=
  u^s/(m.choose s:ℝ)

theorem forest_polarized_pair_coeff_identity (m s : ℕ) (hs : s+2≤m) (u : ℝ) :
    (forestPolarizedCoefficient m (s+1) u)^2 * ((m:ℝ)-s) * ((s:ℝ)+2) =
      forestPolarizedCoefficient m s u * forestPolarizedCoefficient m (s+2) u *
        ((m:ℝ)-s-1)*((s:ℝ)+1) := by
  let a := (m.choose s:ℝ)
  let b := (m.choose (s+1):ℝ)
  let c := (m.choose (s+2):ℝ)
  have ha : 0<a := by unfold a; exact_mod_cast Nat.choose_pos (show s≤m by omega)
  have hb : 0<b := by unfold b; exact_mod_cast Nat.choose_pos (show s+1≤m by omega)
  have hc : 0<c := by unfold c; exact_mod_cast Nat.choose_pos hs
  have h1 : b*((s:ℝ)+1)=a*((m:ℝ)-s) := by
    unfold a b
    rw [←Nat.cast_sub (show s≤m by omega)]
    exact_mod_cast Nat.choose_succ_right_eq m s
  have h2 : c*((s:ℝ)+2)=b*((m:ℝ)-s-1) := by
    unfold b c
    rw [show (m:ℝ)-s-1=(m:ℝ)-((s+1:ℕ):ℝ) by push_cast; ring,
      ←Nat.cast_sub (show s+1≤m by omega)]
    exact_mod_cast Nat.choose_succ_right_eq m (s+1)
  have h : a*c*(((m:ℝ)-s)*((s:ℝ)+2))=b^2*(((m:ℝ)-s-1)*((s:ℝ)+1)) := by
    calc
      _ = (a*((m:ℝ)-s))*(c*((s:ℝ)+2)) := by ring
      _ = _ := by rw [←h1,h2]; ring
  simp only [forestPolarizedCoefficient,pow_add,pow_one]
  change (u^s*u/b)^2*((m:ℝ)-s)*((s:ℝ)+2)=u^s/a*(u^s*u^2/c)*((m:ℝ)-s-1)*((s:ℝ)+1)
  field_simp [ha.ne',hb.ne',hc.ne']
  linear_combination ((u^s)^2*u^2)*h

theorem forest_polarized_link_determinant_nonpos (m s t : ℕ)
    (hs : s+2≤m) (ht : 0<t) (htm : t≤m-s) (u : ℝ) (hu : 0<u) :
    ((1-(t:ℝ)⁻¹)*forestPolarizedCoefficient m (s+2) u)*
      ((1-((s:ℝ)+2)⁻¹)*forestPolarizedCoefficient m s u)≤
      (forestPolarizedCoefficient m (s+1) u)^2 := by
  let M := (m:ℝ)-s
  let d := (s:ℝ)+2
  let w₀ := forestPolarizedCoefficient m s u
  let w₁ := forestPolarizedCoefficient m (s+1) u
  let w₂ := forestPolarizedCoefficient m (s+2) u
  have hMt : (t:ℝ)≤M := by unfold M; rw [←Nat.cast_sub (show s≤m by omega)]; exact_mod_cast htm
  have ht0 : 0<(t:ℝ) := by exact_mod_cast ht
  have hM : 0<M := ht0.trans_le hMt
  have hd₁ : 1≤d := by unfold d; linarith [Nat.cast_nonneg (α:=ℝ) s]
  have hd : 0<d := zero_lt_one.trans_le hd₁
  have hw0 : 0≤w₀ := by unfold w₀ forestPolarizedCoefficient; positivity
  have hw2 : 0≤w₂ := by unfold w₂ forestPolarizedCoefficient; positivity
  have hD : (1-d⁻¹)*w₀≥0 := mul_nonneg (by simpa using inv_le_one_of_one_le₀ hd₁) hw0
  have hInv : M⁻¹≤(t:ℝ)⁻¹ := inv_anti₀ ht0 hMt
  have hA : w₁^2*M*d=w₀*w₂*(M-1)*(d-1) := by
    have h := forest_polarized_pair_coeff_identity m s hs u
    change w₁^2*M*d=w₀*w₂*(M-1)*((s:ℝ)+1) at h
    rw [show d-1=(s:ℝ)+1 by unfold d; ring]
    exact h
  have hB : ((1-M⁻¹)*w₂)*((1-d⁻¹)*w₀)=w₁^2 := by
    apply (mul_right_cancel₀ (mul_pos hM hd).ne')
    calc
      _ = w₀*w₂*(M-1)*(d-1) := by field_simp [hM.ne',hd.ne']; ring
      _ = _ := by rw [←hA]; ring
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left hInv 1) hw2) hD).trans_eq hB

end
end JSP960.CriticalQuery.Predictable
