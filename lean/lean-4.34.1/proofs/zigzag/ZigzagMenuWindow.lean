module

public import ZigzagMenuTests
@[expose] public section

/-! The same short-bracket tests give both high-phase windows. The tested
radius may exceed the fluctuation scale, but the error and repair budget
must be of smaller order than the scale. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue
variable {u A B r : ℕ → ℕ} {δ d v : ℝ}

def rejects (n a b : ℕ) (R w : ℝ) :=
  univ.filter (fun G : Graph n => ¬ Excludes G a b R w)

def misses (n a b r : ℕ) (R w : ℝ) :=
  univ.filter (fun G : Graph n => ¬ Constructs G a b r R w)

theorem comparison (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hd : 1/3 < δ) (hd' : δ < 1) (hr : max δ (1-δ) < d) (hd1 : d < 1)
    (hv : 0 < v) (hv' : v < zig δ)
    (hr' : ∀ᶠ i in atTop, (r i:ℝ) ≤ (u i:ℝ)^v)
    (lo : rare (u:=u) fun i => rejects (u i) (A i) (B i) ((u i:ℝ)^d) ((u i:ℝ)^v))
    (up : rare (u:=u) fun i => misses (u i) (A i) (B i) (r i) ((u i:ℝ)^d) ((u i:ℝ)^v)) :
    Menu.Comparison u A B δ := by
  let w i := (u i:ℝ)^v
  let error i := w i + (w i+1)*Tilt.slope (u i) (A i)
  have hn := OrderAt.base h.large
  have hw : OrderAt u w v := by simpa only [w,mul_one] using hn.power v
  have hR := hn.power d
  rw [mul_one] at hR
  have he := price_order h hb hd.le hd'.le
  have herr : OrderAt u error v := by
    have ht := hw.add (((hw.add (OrderAt.fixed h.large zero_lt_one) h.large).mul (Tilt.slow h))) h.large
    simpa only [max_eq_left hv.le,add_zero,max_self] using ht
  have hvd : v < d := by unfold zig at hv';linarith [le_max_left δ (1-δ)]
  have h4 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have hsmall := hw.smaller (hR.div h4) h.large (by linarith)
  have hroom := (hw.add h2 h.large).smaller (hR.div h2) h.large (by
    rw [max_eq_left hv.le]; linarith)
  have hsafe := ((h4.mul hR).mul (h.small.nat 2)).smaller hn h.large (by norm_num; linarith)
  refine ⟨_,fun i => offset (u i) (A i) (B i),error,he,
    herr.pos.mono (fun _ hi => hi.le),
    (herr.div (Menu.span_rate h hb he)).zero h.large (sub_neg.mpr hv'),?_⟩
  refine rare.sub ((shock_rare h hb hd.le hd' hr).add (lo.add up)) ?_
  filter_upwards [center_spec h hd.le hd'.le, h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop 50),Root.enough h,Mixed.eventual_steep h,
    hsafe,hsmall,hroom,hr'] with i hc hn' ha ha' hs hsafe' hw' hroom' hr'' G hg
  by_contra hbad
  simp only [mem_union,not_or] at hbad
  have hl := not_not.mp (fun hx => hbad.2.1 (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have hu := not_not.mp (fun hx => hbad.2.2 (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have ha50 : 50 ≤ A i := by exact_mod_cast ha
  have h4a : 4*A i ≤ u i := by nlinarith
  obtain ⟨hk,ht⟩ := invert hn' ha50 h4a hs hc.1 hsafe'.le hw'
    ((add_le_add_left hr'' _).trans hroom'.le) hbad.1 hl hu
  exact (mem_filter.mp hg).2 ⟨hk,ht.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (add_le_add_left hr'' _) (slope_nn _ _)) _)⟩

#print axioms comparison
end Response.Zigzag.Replica.MenuAnchor
