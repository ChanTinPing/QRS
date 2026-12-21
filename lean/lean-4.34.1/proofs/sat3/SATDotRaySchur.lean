module

public import SATDotRayRowBound
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset
set_option maxHeartbeats 900000

def rad (a : Ix) := weight a.1

theorem rad_pos (a : Ix) : 0 < rad a := by unfold rad weight; positivity

def billOf (x : Ix → ℝ) (a b : Ix) := x a ^ 2 / rad a * (out a b * price b) / price a

theorem bill_pair (x : Ix → ℝ) (a b : Ix) :
    2 * (x a * out a b * x b / rad a) ≤ billOf x a b + billOf x b a := by
  have hh := recip a b
  change out a b / rad a = out b a / rad b at hh
  have hp := pp a
  have hq := pp b
  have hn : 0 ≤ out a b / rad a := by
    apply div_nonneg _ (rad_pos _).le
    rw [out]
    split
    · exact le_rfl
    · exact pos_pos _ _
  have ht (u v : Ix) : billOf x u v = out u v / rad u * (x u^2 * price v / price u) := by
    unfold billOf; ring
  rw [ht,ht,←hh,show 2 * (x a * out a b * x b / rad a) =
    out a b / rad a * (2 * x a * x b) by ring,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hn
  field_simp
  nlinarith only [sq_nonneg (x a * price b - x b * price a)]

theorem bill_row (x : Ix → ℝ) (a : Ix) (k : ℕ) :
    (∑ b ∈ grid k, billOf x a b) ≤ x a^2 / rad a * diagonal a := by
  have hp := pp a
  have hw := rad_pos a
  rw [←mul_le_mul_iff_left₀ hp]
  simp only [billOf,←sum_div,←mul_sum,div_mul_cancel₀ _ hp.ne',mul_assoc]
  have h := row_bound a k
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (show 0 ≤ x a^2 / rad a by positivity)

theorem prices (x : Ix → ℝ) (k : ℕ) :
    (∑ a ∈ grid k, ∑ b ∈ grid k, x a * out a b * x b / rad a) ≤
      ∑ a ∈ grid k, x a^2 / rad a * diagonal a := by
  have hp := sum_le_sum (s:=grid k) fun a _ => sum_le_sum
    (s:=grid k) fun b _ => bill_pair x a b
  simp only [←mul_sum,sum_add_distrib] at hp
  have ht : (∑ a ∈ grid k, ∑ b ∈ grid k, billOf x b a) =
      ∑ a ∈ grid k, ∑ b ∈ grid k, billOf x a b := sum_comm
  rw [ht] at hp
  exact le_trans (by linarith only [hp]) (sum_le_sum (s:=grid k) fun a _ => bill_row x a k)

def rent (x : Ix → ℝ) (a b : Ix) := x a * pos a b * x b / rad a

theorem restrict {k : ℕ} (hk : 96 ≤ k) (f : Ix → ℝ) :
    (∑ a ∈ grid k, if kept a then f a else 0) = ∑ a ∈ range 96 ×ˢ range 26, f a := by
  have h : (grid k).filter kept = range 96 ×ˢ range 26 := by
    apply Finset.ext
    intro a
    rw [mem_filter,grid,mem_product,mem_product,mem_range,mem_range,mem_range,mem_range,kept]
    omega
  rw [←sum_filter,h]

theorem crop (x : Ix → ℝ) {k : ℕ} (hk : 96 ≤ k) :
    (∑ a ∈ grid k, ∑ b ∈ grid k, rent x a b) ≤
      (∑ a ∈ range 96 ×ˢ range 26, ∑ b ∈ range 96 ×ˢ range 26, rent x a b) +
      ∑ a ∈ grid k, x a^2 / rad a * diagonal a := by
  have he (a b : Ix) : rent x a b =
      (if kept a then if kept b then rent x a b else 0 else 0) + x a*out a b*x b/rad a := by
    by_cases h : kept a <;> by_cases g : kept b <;> simp [rent,h,g,out]
  have he' (a : Ix) : (∑ b ∈ grid k, rent x a b) =
      (if kept a then ∑ b ∈ range 96 ×ˢ range 26, rent x a b else 0) +
       ∑ b ∈ grid k, x a*out a b*x b/rad a := by
    conv_lhs => arg 2; ext b; rw [he]
    rw [sum_add_distrib]
    split
    · rw [restrict hk (rent x a)]
    · simp
  simp only [he',sum_add_distrib]
  rw [restrict hk (fun a => ∑ b ∈ range 96 ×ˢ range 26, rent x a b)]
  exact add_le_add le_rfl (prices x k)

#print axioms crop
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

