module

public import BookJointSurvivalCavityForcing
public import BookPrivateCavitySameMStaticTrueDegreeGateSourceBounds
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_face_weight_small_ball {r x y a b c : ℝ} (hr0 : 0≤r) (hr : r≤1/4)
    (hx : |x|≤r) (hy : |y|≤r) (ha : |a|≤r) (hb : |b|≤r) (hc : |c|≤r) :
    |cavityFaceWeight x y a b c|≤32 := by
  have hF := cavityFace_linear_error hr0 hr hx hy ha hb hc
  have hX : |1+x+y+a+b+c|≤1+5*r := by
    linarith only [abs_add_le (1:ℝ) x,abs_add_le (1+x) y,abs_add_le (1+x+y) a,abs_add_le (1+x+y+a) b,
      abs_add_le (1+x+y+a+b) c,abs_one (α:=ℝ),hx,hy,ha,hb,hc]
  have H := abs_add_le (cavityFaceWeight x y a b c-(1+x+y+a+b+c)) (1+x+y+a+b+c)
  simp only [sub_add_cancel] at H
  have hR : r^2≤(1/4:ℝ)^2 := pow_le_pow_left₀ hr0 hr 2
  nlinarith only [H,hF,hX,hR,hr]

theorem degree_gate_physical_forcing_upper (A : Finset Offer) (e : Edge) (τ : Offer)
    (a h : ℝ) (ha : 0≤a) (ha1 : a≤1) (hh : 0<h)
    (x y b c d : Offer→ℝ) {r : ℝ} (hr0 : 0≤r) (hr : r≤1/4)
    (hR : ∀ t∈A,|x t|≤r∧|y t|≤r∧|b t|≤r∧|c t|≤r∧|d t|≤r) :
    |(∑ t∈A.filter (fun q=>e∈q.edges),(degreeGateAttenuation a e t τ-1)*
      cavityFaceWeight (x t) (y t) (b t) (c t) (d t))/h|≤96/h := by
  rw [abs_div,abs_of_pos hh]
  have H := degree_gate_attenuation_row_source A e τ a 32
    (fun t=>cavityFaceWeight (x t) (y t) (b t) (c t) (d t)) (by norm_num) (fun t ht=>by
      obtain ⟨hx,hy,hb,hc,hd⟩ := hR t ht
      exact degree_gate_face_weight_small_ball hr0 hr hx hy hb hc hd)
  apply div_le_div_of_nonneg_right _ hh.le
  rw [abs_of_nonneg ha] at H
  linarith only [H,ha1]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
