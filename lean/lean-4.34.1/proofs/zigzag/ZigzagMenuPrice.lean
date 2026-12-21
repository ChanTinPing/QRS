module

public import ZigzagMenuCenter
public import ZigzagMenuMass
@[expose] public section

/-! Deterministic price for the second layer and its uniform error over a
power-sized bracket. Use the ambient graph mean in the denominator. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt
variable {u A B : ℕ → ℕ} {δ v d : ℝ}

def price (n a b : ℕ) :=
  topCount n a (center n a) 0 / expected n b

def offset (n a b : ℕ) :=
  let e := price n a b;
  -(1-exp (-e)) * (expected n b + e*expected n b)

theorem center_order (h : Peak u A δ) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) :
    OrderAt u (fun i => center (u i) (A i)) 1 :=
  Root.sandwich_order (Root.k_order h (9/4)) (Root.k_order h (15/4)) h.large
    ((center_spec h hd hd').mono fun _ hi => hi.1)

theorem center_narrow (h : Peak u A δ) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) :
    ∀ᶠ i in atTop, narrow (u i) (A i) (center (u i) (A i)) := by
  filter_upwards [center_spec h hd hd',h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop 50)] with i hi hn ha
  exact segment_narrow hn (by exact_mod_cast ha) hi.1

theorem price_order (h : Peak u A δ) (hb : Peak u B (1+δ)) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) :
    OrderAt u (fun i => price (u i) (A i) (B i)) (-δ) := by
  have ht := top_scale h.large (center_order h hd hd')
    ((center_narrow h hd hd').mono fun _ hi => hi.1)
  rw [show -δ = 1-(1+δ) by ring]
  exact ht.div hb.amount

theorem variation_window (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hd : 1/3 ≤ δ) (hd' : δ ≤ 1) (hv : d-δ < v) :
    ∀ᶠ i in atTop, ∀ (K : ℝ) (s : ℕ), Bracket (u i) (A i) K → fits (u i) (A i) s →
      |K-center (u i) (A i)| ≤ (u i:ℝ)^d → (s:ℝ) ≤ (u i:ℝ)^d →
      let e := price (u i) (A i) (B i)
      e * |topCount (u i) (A i) K s - e * expected (u i) (B i)| ≤ (u i:ℝ)^v := by
  have he := price_order h hb hd hd'
  have hn := OrderAt.base h.large
  have ha := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  have hz := (OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)).mul (hn.power d)
  have ht := (he.mul (ha.mul hz)).smaller (hn.power v) h.large (by simp; linarith)
  filter_upwards [center_narrow h hd hd',he.pos,hb.amount.pos,ht] with i hi ep hp ht'
  intro K s hk hs hr hs'
  dsimp only
  have eq : price (u i) (A i) (B i) * expected (u i) (B i) =
      topCount (u i) (A i) (center (u i) (A i)) 0 := div_mul_cancel₀ _ hp.ne'
  rw [eq]
  refine le_trans (mul_le_mul_of_nonneg_left ((top_variation hk hi.1 hs).trans ?_) ep.le) ht'.le
  exact mul_le_mul_of_nonneg_left (by linarith only [hr,hs']) (by positivity)

theorem room (hd : 1/3 < δ) (hd' : δ < 1) :
    ∃ d v : ℝ, max δ (1-δ) < d ∧ d < 1 ∧ d-δ < v ∧ v < zig δ := by
  have hu : max δ (1-δ) < min 1 (δ+zig δ) := by
    unfold zig
    exact lt_min (max_lt hd' (by linarith)) (max_lt (by linarith [le_max_left δ (1-δ)])
      (by linarith [le_max_right δ (1-δ)]))
  obtain ⟨d,h1,h2⟩ := exists_between hu
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  obtain ⟨v,h5,h6⟩ := exists_between (show d-δ < zig δ by linarith)
  exact ⟨d,v,h1,h3,h5,h6⟩

#print axioms price_order
#print axioms variation_window
#print axioms room
end Response.Zigzag.Replica.MenuAnchor
