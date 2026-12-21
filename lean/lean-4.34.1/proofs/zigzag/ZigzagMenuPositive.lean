module

public import ZigzagExclWindow
public import Response.Zigzag.Slow
@[expose] public section

/-! Permit arbitrarily small *constant* margins on the natural scale.
This also covers subsequences crossing phase 1/2, without any power
saving on the positive test. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue
variable {u A B r : ℕ → ℕ} {δ d v : ℝ}

def scale (n a b : ℕ) := Menu.span n a b (price n a b)

theorem reduce_positive (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hab : ∀ᶠ i in atTop, A i = B i+1)
    (hd : 1/3 < δ) (hd' : δ < 1) (hr : max δ (1-δ) < d) (hd1 : d < 1)
    (hv : d-δ < v) (hv' : v < zig δ)
    (hr' : ∀ᶠ i in atTop, (r i:ℝ) ≤ (u i:ℝ)^v)
    (up : ∀ ε : ℝ, 0 < ε → rare (u:=u) fun i =>
      misses (u i) (A i) (B i) (r i) ((u i:ℝ)^d) (ε*scale (u i) (A i) (B i))) :
    Menu.Comparison u A B δ := by
  let S i := scale (u i) (A i) (B i)
  let D i := (u i:ℝ)^d
  let w i := (u i:ℝ)^v
  let loss (i : ℕ) (ε : ℝ) := misses (u i) (A i) (B i) (r i) (D i) (ε*S i)
  obtain ⟨η,hη,hηp,hηe⟩ := Response.Zigzag.slow
    (fun i ε => fraction (loss i ε) ≤ ε)
    (fun ε hp => ((up ε hp).eventually (gt_mem_nhds hp)).mono fun _ h => h.le)
  have hm : rare (u:=u) (fun i => loss i (η i)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη
      (Eventually.of_forall fun _ => fraction_nonneg _) hηe
  let error i := w i + (w i+1)*Tilt.slope (u i) (A i)
  have he := price_order h hb hd.le hd'.le
  have ht : OrderAt u S (zig δ) := Menu.span_rate h hb he
  have hn := OrderAt.base h.large
  have hv0 : 0 < v := by linarith [(max_lt_iff.mp hr).1]
  have hw : OrderAt u w v := by simpa only [w,mul_one] using hn.power v
  have hD : OrderAt u D d := by simpa only [D,mul_one] using hn.power d
  have herr : OrderAt u error v := by
    have ht := hw.add ((hw.add (OrderAt.fixed h.large zero_lt_one) h.large).mul (Tilt.slow h)) h.large
    simpa only [max_eq_left hv0.le,add_zero,max_self] using ht
  have hzd : zig δ < d := by unfold zig; linarith [le_max_left δ (1-δ)]
  have h4 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have hsmall := (hw.add ht h.large).smaller (hD.div h4) h.large (by
    rw [max_eq_right hv'.le]; linarith)
  have hroom := (hw.add h2 h.large).smaller (hD.div h2) h.large (by
    rw [max_eq_left hv0.le]; linarith)
  have hsafe := ((h4.mul hD).mul (h.small.nat 2)).smaller hn h.large (by norm_num; linarith)
  refine ⟨_,fun i => offset (u i) (A i) (B i),fun i => error i+η i*S i,he,?_,?_,?_⟩
  · filter_upwards [herr.pos,ht.pos] with i hi hi'
    exact add_nonneg hi.le (mul_pos (hηp i) hi').le
  · have hlim := ((herr.div ht).zero h.large (sub_neg.mpr hv')).add hη
    rw [zero_add] at hlim
    apply hlim.congr'
    filter_upwards [ht.pos] with i hi
    change error i / S i + η i = (error i+η i*S i)/S i
    rw [add_div (error i) (η i*S i),mul_div_cancel_right₀ _ hi.ne']
  have lo := Laplace.window h hb hab hd hd' hr hd1 hv hv'
  refine rare.sub ((shock_rare h hb hd.le hd' hr).add (lo.add hm)) ?_
  filter_upwards [center_spec h hd.le hd'.le, h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop 50),Root.enough h,Mixed.eventual_steep h,
    hsafe,hsmall,hroom,hr',ht.pos,hw.pos,hη.eventually (gt_mem_nhds zero_lt_one)]
    with i hc hn' ha ha' hs hsafe' hw' hroom' hr'' hS hw0 hη' G hg
  by_contra hbad
  simp only [mem_union,not_or] at hbad
  have hl := not_not.mp (fun hx => hbad.2.1 (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have hu := not_not.mp (fun hx => hbad.2.2 (mem_filter.mpr ⟨mem_univ _,hx⟩))
  have ha50 : 50 ≤ A i := by exact_mod_cast ha
  have h4a : 4*A i ≤ u i := by nlinarith
  have hε := mul_pos (hηp i) hS
  have hmargin : w i + η i*S i < D i/4 :=
    lt_of_le_of_lt (add_le_add_right (mul_le_of_le_one_left hS.le hη'.le) _) hw'
  have hlo : Excludes G (A i) (B i) (D i) (w i + η i*S i) := by
    intro k hk hK hχ
    exact le_trans (neg_le_neg (le_add_of_nonneg_right hε.le)) (hl k hk hK hχ)
  have hup : Constructs G (A i) (B i) (r i) (D i) (w i + η i*S i) :=
    fun k hk hK hsc => hu k hk hK ((le_add_of_nonneg_left hw0.le).trans_lt hsc)
  obtain ⟨hk,hval⟩ := invert hn' ha50 h4a hs hc.1 hsafe'.le hmargin
    ((add_le_add_left hr'' _).trans hroom'.le) hbad.1 hlo hup
  refine (mem_filter.mp hg).2 ⟨hk,hval.trans ?_⟩
  unfold error
  change (r i:ℝ) ≤ w i at hr''
  linarith only [mul_le_mul_of_nonneg_right hr'' (slope_nn (u i) (A i))]

#print axioms reduce_positive
end Response.Zigzag.Replica.MenuAnchor
