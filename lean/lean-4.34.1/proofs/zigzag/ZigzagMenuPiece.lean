module

public import ZigzagMenuFraction
public import ZigzagPosMomCover
public import ZigzagShadowWindow
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

variable {t z : ℝ} {R : ℕ → ℕ}

set_option maxHeartbeats 750000 in
theorem one_band (h : Peak u (fun i => B i+1) δ) (hb : Peak u B (1+δ))
    (hR : OrderAt u (fun i => (R i:ℝ)+1) v) (hv : 0 < v)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2)
    (hd : max δ (1-δ) < d) (ht : d < t) (ht' : t < (1+δ)/2)
    (hw : d-δ < w) (hw' : 0.1 < w) (hw1 : w < zig δ)
    (ep : 0 < ε) (z : ℝ) :
    rare (u:=u) fun i => band (u i) (B i+1) (B i) (R i) ((u i:ℝ)^d) ε z := by
  have he : δ < t := (max_lt_iff.mp hd).1.trans ht
  have hn := OrderAt.base h.large
  obtain ⟨ρ,hρ,ha⟩ := CountGate.damageBad_rare h lo (by linarith) hv
  have hx := Shadow.negligible h hb (Eventually.of_forall (fun _ => rfl))
    (by linarith) (by linarith) he
  have hc := count_tail h (hn.power d) (by linarith [(max_lt_iff.mp hd).1])
  have hh := hx.add (ha.add (hc.add (waste_rare h hi)))
  let bad i := (univ.filter (Shadow.excess (B i) ((u i:ℝ)^t))) ∪
    (CountGate.damageBad (u i) (B i+1) v ρ ∪
    (univ.filter (fun G : Graph (u i) => (u i:ℝ)^d < (count (B i+1) G:ℝ)) ∪
    univ.filter (fun G : Graph (u i) => (u i:ℝ)^(0.1:ℝ) < waste (B i+1) G)))
  let Q i := band (u i) (B i+1) (B i) (R i) ((u i:ℝ)^d) ε z
  have hr : rare (u:=u) fun i => Q i \ bad i := by
    apply tendsto_order.2
    constructor
    · intro x hp
      exact Eventually.of_forall fun i => hp.trans_le (fraction_nonneg _)
    intro x hp
    let κ := ε/16
    have hk : 0 < κ := by unfold κ; positivity
    have hS := Menu.span_rate h hb (price_order h hb lo.le (by linarith))
    have hfee : 0 < fee z κ := by unfold fee; positivity
    have hf := ((OrderAt.fixed h.large hfee).mul (hn.power w)).smaller
      ((OrderAt.fixed h.large hk).mul hS) h.large (by linarith)
    have ht₁ := ((hn.power d).mul h.small).smaller (hn.power t) h.large (by linarith)
    have ht₂ := (hn.power 0.1).smaller (hn.power w) h.large (by linarith)
    have ht₃ := (OrderAt.fixed h.large zero_lt_one).smaller (hn.power w) h.large (by linarith)
    filter_upwards [covered_window h hb hR lo hi hv z hk hk (show 0 < x/2 by positivity)
      hρ he ht',frames h hb lo.le (by linarith) hd (by linarith) hw,ht₁,ht₂,ht₃,hf,
      (Tilt.price_rate h).pos,hS.pos] with i cover frame ht₁' ht₂' ht₃' hf' price' hS'
    refine lt_of_le_of_lt (band_fraction (L:=(u i:ℝ)^t) (bad i) (show 0 ≤ x/2 by positivity)
      rfl ?_ ?_) (by linarith)
    · intro H hH hs
      exact hH (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hs⟩))
    intro G hG k hK hr hval hy
    simp only [bad,mem_union,not_or] at hG
    have hm : (count (B i+1) G:ℝ) ≤ (u i:ℝ)^d :=
      le_of_not_gt fun a => hG.2.2.1 (mem_filter.mpr ⟨mem_univ _,a⟩)
    have hu : waste (B i+1) G ≤ (u i:ℝ)^(0.1:ℝ) :=
      le_of_not_gt fun a => hG.2.2.2 (mem_filter.mpr ⟨mem_univ _,a⟩)
    refine gate_of_funds frame cover hG.2.1 hK hr hm ht₃'.le ht₁'.le hk price'
      (hu.trans ht₂'.le) ?_
    rw [read_eq frame.base] at hval
    have hl := tilt_le (u i) (B i+1) (B i)
    have hn' : 0 ≤ tilt (u i) (B i+1) (B i) := mul_nonneg frame.price_pos.le (sqrt_nonneg _)
    change fee z κ * (u i:ℝ)^w < κ*scale (u i) (B i+1) (B i) at hf'
    change 0 < scale (u i) (B i+1) (B i) at hS'
    unfold κ at *
    linarith only [hf',hval,mul_le_mul_of_nonneg_left hy hn',
      mul_le_mul_of_nonneg_left hl ep.le,mul_pos ep hS']
  refine rare.sub (hr.add hh) (Eventually.of_forall fun i G hG => ?_)
  by_cases h' : G ∈ bad i
  · exact mem_union_right _ h'
  exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hG,h'⟩)

#print axioms one_band
end Response.Zigzag.Replica.MenuAnchor
