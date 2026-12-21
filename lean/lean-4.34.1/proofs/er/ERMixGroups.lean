module

public import ERMixMargin
public import ERMixCombine
public import ERMixAbsorb
@[expose] public section

/-! The disclosure partition gives a nonempty complement to each
endpoint block. The colours are counted with their original weights. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical
open Response.ER.Reverse (avg_sub avg_right)
open Real
variable {k : ℕ} {d : ℝ} (G : Chart.Grid k) (w : Scale k d)
open MeasureTheory
open Low (frac frac_nn)

structure Groups where
  B : Finset (Fin k)
  H : Finset (Fin k)
  I : Finset (Fin k)
  low : ∀ a ∈ B, t G a a ≤ 0.000001
  high : ∀ a ∈ H, 1-0.000001 ≤ t G a a
  mid : ∀ a ∈ I, 0.000001 < t G a a ∧ t G a a < 1-0.000001
  dis : Disjoint H B
  rest : I = (H ∪ B)ᶜ
  nl : (Bᶜ).Nonempty
  nh : (Hᶜ).Nonempty

theorem groups_exist (lo : ¬ Chart.Low G.law) (hi : ¬ Chart.High G.law) : Nonempty (Groups G) := by
  have e (a : Fin k) : (k:ℝ) * (∫ z, (z.2.val a)^2 ∂G.law.toMeasure) = t G a a := by
    change Chart.moment G.law a = _
    rw [G.mom]
    simp only [t,P,sq]
  simp only [Chart.Low,Chart.High,e] at lo hi
  push Not at lo hi
  obtain ⟨a,ha⟩ := lo
  obtain ⟨b,hb⟩ := hi
  let B := univ.filter fun a => t G a a ≤ 0.000001
  let H := univ.filter fun a => 1-0.000001 ≤ t G a a
  refine ⟨⟨B,H,(H ∪ B)ᶜ,fun x hx => (mem_filter.mp hx).2,fun x hx =>
    (mem_filter.mp hx).2,?_,?_,rfl,⟨a,?_⟩,⟨b,?_⟩⟩⟩
  · intro x hx
    simp only [B,H,mem_compl,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at hx
    exact hx.symm
  · exact disjoint_left.mpr fun x hx hy =>
      (by linarith only [(show 1-0.000001 ≤ t G x x from (mem_filter.mp hx).2),
        (show t G x x ≤ 0.000001 from (mem_filter.mp hy).2)])
  · simpa only [B,mem_compl,mem_filter,mem_univ,true_and,not_le] using ha
  · simpa only [H,mem_compl,mem_filter,mem_univ,true_and,not_le] using hb

variable {G} (R : Groups G)
namespace Groups
theorem total (f : Fin k → ℝ) :
    (∑ a ∈ R.B, f a) + (∑ a ∈ R.H, f a) + (∑ a ∈ R.I, f a) = ∑ a, f a := by
  rw [R.rest,add_comm (∑ a ∈ R.B, f a),←sum_union R.dis,sum_add_sum_compl]

theorem outside (f : Fin k → ℝ) :
    (∑ a ∈ R.H, f a) + (∑ a ∈ R.I, f a) = ∑ a ∈ R.Bᶜ, f a := by
  linarith only [R.total f,sum_add_sum_compl R.B f]

include w
theorem full : frac R.B + frac R.H + frac R.I = 1 := by
  have e := R.total (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,Fintype.card_fin] at e
  rw [frac,frac,frac,←add_div,←add_div,e,div_self w.kp.ne']

theorem nonlo : 1/(k:ℝ) ≤ frac R.H + frac R.I := by
  rw [frac,frac,←add_div]
  have e := R.outside (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e
  rw [e]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_pos.mpr R.nl) w.kp.le

theorem nonhi : 1/(k:ℝ) ≤ frac R.B + frac R.I := by
  have e := R.total (fun _ => 1)
  have f := sum_add_sum_compl R.H (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at e f
  rw [frac,frac,←add_div,show (R.B.card:ℝ)+R.I.card = R.Hᶜ.card by linarith]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_pos.mpr R.nh) w.kp.le

end Groups
#print axioms groups_exist
end Response.ERLower.Mixed
