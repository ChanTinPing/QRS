module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! A symmetric map contractive on a bounded packet of observations is
contractive in Hilbert norm. We need only approximation of each image by
inputs in the packet, not closedness or an a priori bounded extension. -/

noncomputable section
namespace Response.SATSign.Middle
open Set
open scoped RealInnerProductSpace

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem grow_packet (a b : X → H) (S : Set X)
    (hs : ∀ x y, ⟪b x,a y⟫ = ⟪a x,b y⟫)
    (hc : ∀ x ∈ S, b x ∈ closure (a '' S))
    {x : X} (hx : x ∈ S) {q : ℝ} (hq : 1 < q) (hr : q * ‖a x‖ < ‖b x‖) :
    ∃ y ∈ S, q * ‖a y‖ < ‖b y‖ ∧ q * ‖b x‖ < ‖b y‖ := by
  let U := {z : H | ‖a x‖ * (q * ‖z‖) < ⟪b x,z⟫ ∧ ‖a x‖ * (q * ‖b x‖) < ⟪b x,z⟫}
  have ho : IsOpen U := by
    have h₁ : IsOpen {z : H | ‖a x‖ * (q * ‖z‖) < ⟪b x,z⟫} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    have h₂ : IsOpen {z : H | ‖a x‖ * (q * ‖b x‖) < ⟪b x,z⟫} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact h₁.inter h₂
  have hp : 0 < ‖b x‖ := (mul_nonneg (by linarith : 0 ≤ q) (norm_nonneg _)).trans_lt hr
  have hm : b x ∈ U := by
    have hh : ‖a x‖ * (q * ‖b x‖) < ⟪b x,b x⟫ := by
      rw [mul_left_comm,← mul_assoc,real_inner_self_eq_norm_mul_norm]
      exact mul_lt_mul_of_pos_right hr hp
    exact ⟨hh,hh⟩
  obtain ⟨_,hz,y,hy,rfl⟩ := mem_closure_iff.mp (hc x hx) U ho hm
  have he := (hs x y).trans_le (real_inner_le_norm (a x) (b y))
  exact ⟨y,hy,lt_of_mul_lt_mul_left (hz.1.trans_le he) (norm_nonneg _),
    lt_of_mul_lt_mul_left (hz.2.trans_le he) (norm_nonneg _)⟩

theorem symmetric_packet (a b : X → H) (S : Set X)
    (hs : ∀ x y, ⟪b x,a y⟫ = ⟪a x,b y⟫)
    (hc : ∀ x ∈ S, b x ∈ closure (a '' S))
    (hb : ∀ x ∈ S, ‖b x‖ ≤ 1) {x : X} (hx : x ∈ S) :
    ‖b x‖ ≤ ‖a x‖ := by
  by_contra! h
  obtain ⟨q,hq,hr⟩ : ∃ q : ℝ, 1 < q ∧ q * ‖a x‖ < ‖b x‖ := by
    rcases (norm_nonneg (a x)).eq_or_lt with ha|ha
    · exact ⟨2,by norm_num,by rw [← ha,mul_zero]; exact ha.trans_lt h⟩
    obtain ⟨q,hq,hq'⟩ := exists_between ((one_lt_div ha).mpr h)
    exact ⟨q,hq,(lt_div_iff₀ ha).mp hq'⟩
  have hd (n : ℕ) : ∃ y ∈ S, q * ‖a y‖ < ‖b y‖ ∧ q^n * ‖b x‖ ≤ ‖b y‖ := by
    induction n with
    | zero => exact ⟨x,hx,hr,by simp⟩
    | succ n ih =>
      obtain ⟨y,hy,h₁,h₂⟩ := ih
      obtain ⟨z,hz,h₃,h₄⟩ := grow_packet a b S hs hc hy hq h₁
      refine ⟨z,hz,h₃,?_⟩
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hq.le)).trans h₄.le
  have hp := (norm_nonneg _).trans_lt h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/‖b x‖) hq
  obtain ⟨y,hy,_,h₁⟩ := hd n
  exact (not_lt_of_ge (h₁.trans (hb y hy))) ((div_lt_iff₀ hp).mp hn)

end Response.SATSign.Middle
