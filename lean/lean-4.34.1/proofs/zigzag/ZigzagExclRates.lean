module

public import ZigzagExclSum
@[expose] public section

/-! The mixed costs of the conditional Laplace estimate have exponent zero.
The tagged mean has order n^(1+δ) and each tag has order n^(−δ). -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Laplace
open Residue
variable {u b : ℕ → ℕ} {δ d m r : ℝ} {e : ℕ → ℝ}

theorem lift_rate (h : Peak u b (1+δ)) (hd : δ < 1) :
    OrderAt u (fun i => liftCost (u i) (b i)) 0 := by
  have hh := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have he := (h.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul
    ((hh.mul (Cover.prem_rate h)).mul
      (Cover.bill_rate h (by decide : 2 ≤ 3) (by decide : 0 ≤ 2) (le_refl 0)))
  push_cast at he
  rw [zero_mul, sub_zero, max_eq_right (by linarith : 1+δ-2 ≤ 0)] at he
  simpa only [liftCost,max_self,zero_add] using he

theorem expense_rate (h : Peak u b (1+δ)) (hd : 0 < δ) (hd' : δ < 1)
    (hd₂ : d < 1) (he : OrderAt u e (-δ)) :
    OrderAt u (fun i => expense (u i) (b i) (e i) ((u i:ℝ)^d) 1) 0 := by
  have hn := OrderAt.base h.large
  have ho := OrderAt.fixed h.large zero_lt_one
  have hs := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  push_cast at hs
  rw [zero_mul,zero_sub,max_eq_left (by linarith : 1+δ-2 ≥ -1)] at hs
  have hk := h.amount.mul ((h.small.div hn).nat 2)
  have ht := ((Root.next h).add ho h.large).mul (lift_rate h hd')
  have hu := he.mul (h.amount.mul hs)
  have hv := (((hn.power d).add hn h.large).mul ((h.small.add ho h.large).nat 2)).mul hk
  have hh := he.mul ((ht.add hu h.large).add hv h.large)
  push_cast at hh
  convert hh using 1
  · rfl
  rw [mul_one, max_eq_right hd₂.le, max_self, max_eq_left (by linarith : 1+δ-1 ≥ 0)]
  ring_nf
  simp

theorem eventually_ready (h : Peak u b (1+δ))
    (hd₂ : d < 1) (he : OrderAt u e (-δ)) (hr : 0 < r) (hr' : r ≤ 0.001) (m : ℝ) :
    ∀ᶠ i in atTop, Ready (u i) (b i) (e i) ((u i:ℝ)^d) 1 r ((u i:ℝ)^(m-1)) := by
  have hn := OrderAt.base h.large
  have ha := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  have hs := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)).mul (hn.power d)).mul ha
  have ht := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul (hn.power d)).mul ha
  have hw := hs.smaller hn h.large (by simp; linarith)
  have hx := ht.smaller (hn.mul (OrderAt.fixed h.large hr)) h.large (by simp; linarith)
  filter_upwards [Cover.starts h,Cover.falling h,h.big.eventually (eventually_ge_atTop 2),
    h.lt,he.pos,hw,hx] with i hi hi' hb hn' he hw hx
  exact ⟨hi,hi',by exact_mod_cast hb,hn'.le,he.le,hr',hr.le,by positivity,hw.le,hx.le⟩

#print axioms expense_rate
end Response.Zigzag.Replica.Laplace
end
