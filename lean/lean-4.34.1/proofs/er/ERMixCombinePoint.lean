module

public import ERMixCross
public import Response.ERLower.QRSColourHighWitness
@[expose] public section

/-! Deterministic splitting of a valid star. Interior contributions
retain the full score, the other two groups mix at a square-root cost. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
variable (h : Scale k d) (H B I : Finset (Fin k))

namespace Split

theorem remove {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * log (x+y) ≤ entropyMass x + y := by
  by_cases hz : x = 0
  · simpa [hz,entropyMass] using hy
  have hp := hx.lt_of_ne (Ne.symm hz)
  have p := log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg hp hy) hp)
  rw [Real.log_div (by positivity) hz] at p
  have q := mul_le_mul_of_nonneg_left p hx
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hz,mul_one] at q
  unfold entropyMass
  linarith

theorem one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * log (x+y) ≤ entropyMass x + 2*√(x*y) := by
  by_cases hz : x = 0
  · simp [hz,entropyMass]
  have hp := hx.lt_of_ne (Ne.symm hz)
  have p := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos (add_pos_of_pos_of_nonneg hp hy) hp))) hx
  rw [log_sqrt (by positivity),Real.log_div (by positivity) hz,mul_sub,mul_one] at p
  have e : x * √((x+y)/x) ≤ x + √(x*y) := by
    have eq : x * √((x+y)/x) = √(x*(x+y)) := by
      calc
        _ = √(x^2) * √((x+y)/x) := by rw [Real.sqrt_sq hx]
        _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; field_simp
    rw [eq,Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith [mul_nonneg hx (sqrt_nonneg (x*y)),Real.sq_sqrt (mul_nonneg hx hy)]⟩
  unfold entropyMass
  linarith

theorem two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    entropyMass (x+y) ≤ entropyMass x + entropyMass y + 4*√(x*y) := by
  have p := one hy hx
  rw [add_comm y,mul_comm y x] at p
  change (x+y) * log (x+y) ≤ _
  linarith only [one hx hy,p]

theorem block (f : Fin k → ℝ) (hf : ∀ a, 0 ≤ f a) :
    entropyMass (∑ a ∈ H, f a) ≤
      (∑ a ∈ H, entropyMass (f a)) + 4 * ∑ a ∈ H, ∑ b ∈ H.erase a, √(f a * f b) := by
  change (∑ a ∈ H, f a) * log (∑ a ∈ H, f a) ≤ _
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rw [← add_sum_erase _ _ ha]
  refine (one (hf a) (sum_nonneg fun b _ => hf b)).trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  have p := sqrt_sum_le (H.erase a) (fun b => f a * f b) (fun b _ => mul_nonneg (hf a) (hf b))
  linarith only [p,sqrt_nonneg (∑ b ∈ H.erase a, f a * f b)]

end Split

def crossTerm (a : Fin k) (s : Sample G) :=
  (∑ b ∈ H.erase a, √(Ta h.hk G a s * Ta h.hk G b s)) +
    √(Ta h.hk G a s * TG h.hk G B s)

theorem split_point (hd : Disjoint H B) (hi : I = (H ∪ B)ᶜ) (s : Sample G) :
    entropyMass (T h.hk G s) ≤
      entropyMass (TG h.hk G B s) +
      (∑ a ∈ I, Ta h.hk G a s * log (T h.hk G s)) +
      (∑ a ∈ H, entropyMass (Ta h.hk G a s)) +
      TG h.hk G I s + 4 * (∑ a ∈ H, crossTerm G h H B a s) := by
  have eq : T h.hk G s = (TG h.hk G H s + TG h.hk G B s) + TG h.hk G I s := by
    rw [← Ta_sum,hi]
    unfold TG
    rw [← sum_union hd,sum_add_sum_compl]
  have nn := TG_nonneg h.hk G
  have r := Split.remove (add_nonneg (nn H s) (nn B s)) (nn I s)
  rw [← eq] at r
  have e := Split.two (nn H s) (nn B s)
  have p := Split.block H (fun a => Ta h.hk G a s) (fun a => Ta_nonneg h.hk G a s)
  have q : √(TG h.hk G H s * TG h.hk G B s) ≤ ∑ a ∈ H, √(Ta h.hk G a s * TG h.hk G B s) := by
    rw [TG,sum_mul]
    exact sqrt_sum_le H _ fun a _ => mul_nonneg (Ta_nonneg h.hk G a s) (nn B s)
  have t : entropyMass (T h.hk G s) =
      ((TG h.hk G H s + TG h.hk G B s) + TG h.hk G I s) * log (T h.hk G s) :=
    congrArg (· * log (T h.hk G s)) eq
  rw [← sum_mul]
  simp only [crossTerm,sum_add_distrib]
  unfold TG at *
  linarith only [p,q,r,t,e]

#print axioms split_point
end Response.ERLower.Mixed
