module

public import ZigzagPositiveBatch
public import Response.Zigzag.Critical
@[expose] public section

/-! Pass from a single fixed-size family on each good observation fibre to
the unconditional one-sided chromatic window. The rare set need not be
measurable with respect to the observation. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Residue
open Tilt
variable {n b m k r : ℕ} {w ε : ℝ} {G : Graph n}

def LargeType (G : Graph n) (b m k : ℕ) (w : ℝ) (q : ℕ × ℕ) :=
  (batch G b m q).Nonempty ∧ exp w / (k:ℝ)^2 ≤ (batch G b m q).card * baseMass n b k q

def Responds (G : Graph n) (b m r : ℕ) (w ε : ℝ) :=
  Root.valid b m G → ∀ k : ℕ, k = upper b m (2*w) G → narrow n b k → ∀ q, LargeType G b m k w q →
    (((fibre (seen G b)).filter (fun H => k+r < chi H)).card : ℝ) ≤
      (fibre (seen G b)).card * ε

theorem fibre_right (hn : 0 < n) (hb : 50 ≤ b) (hm : 20*m*(b+1) ≤ n)
    (hs : Mixed.steep n b) (hw : 0 ≤ w) (hw' : 4*(w+1)*(b:ℝ)^2 ≤ n)
    (hg : Root.valid b m G) (hp : G ∉ Large.expunge n b m (w/2))
    (hf : Responds G b m r (w/2) ε) :
    (((fibre (seen G b)).filter (fun H => upper b m w G+r < chi H)).card : ℝ) ≤
      (fibre (seen G b)).card * ε := by
  have hk := (right_of_root hn hb hw hw' hg hm hs).1
  have ht := upper_retained hn hb hw hw' hg hm hs hp
  rw [show w-w/2 = w/2 by ring] at ht
  obtain ⟨q,hq⟩ := heavy_batch hk hm ht
  exact hf hg _ (by rw [show 2*(w/2) = w by ring]) hk q hq

variable {u B M R : ℕ → ℕ} {a v : ℝ} {E : ℕ → ℝ}

theorem above_from_batches (h : Peak u B a) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i)
    (hv : 0.15 ≤ v) (hv' : v < 1-a/2)
    (hr : ∀ᶠ i in atTop, (R i:ℝ) ≤ (u i:ℝ)^v)
    (he : Tendsto E atTop (𝓝 0)) (hnn : ∀ᶠ i in atTop, 0 ≤ E i)
    (bad : ∀ i, Finset (Graph (u i))) (hb : rare bad)
    (hf : ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ bad i →
      Responds G (B i) (M i) (R i) ((u i:ℝ)^v/2) (E i)) :
    Root.Above u B M a := by
  let w i := (u i:ℝ)^v
  let ok (i : ℕ) (G : Graph (u i)) :=
    Root.valid (B i) (M i) G ∧ G ∉ Large.expunge (u i) (B i) (M i) (w i/2) ∧ G ∉ bad i
  have hw : OrderAt u w v := by simpa only [w,mul_one] using (OrderAt.base h.large).power v
  have hu : rare (u:=u) (fun i => univ.filter (overshoot (B i) (M i) (R i) (w i) (ok i))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    filter_upwards [mix_sizes h (smaller_cutoff h hm),Mixed.eventual_steep h,hw.pos,
      enough h hw (by linarith) (by linarith),hnn,hf] with i hi hs hw' hx hn hh
    rw [fraction,div_le_iff₀ (by positivity),mul_comm]
    exact upper_marginal (ok i) (by have := hi.2.1; omega) hn fun G hg =>
      fibre_right hi.1 hi.2.1 hi.2.2.2 hs hw'.le hx.1 hg.1 hg.2.1 (hh G hg.2.2)
  have hp : rare (u:=u) (fun i => Large.expunge (u i) (B i) (M i) (w i/2)) := by
    have hd := hw.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
    rw [sub_zero] at hd
    exact Large.pruned h hm hd hv
  have hi : rare (u:=u) (fun i => Root.invalid (u i) (B i) (M i)) :=
    Root.located h ha ha' hm
  obtain ⟨z,hz,hz'⟩ := exists_between hv'
  have h3 := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<3)).mul hw).smaller
    ((OrderAt.base h.large).power z) h.large (by linarith)
  have h1 := (OrderAt.fixed h.large zero_lt_one).smaller hw h.large (by linarith)
  refine ⟨z,hz',rare.sub (hi.add (hp.add (hb.add hu))) ?_⟩
  filter_upwards [h3,h1,hr,mix_sizes h (smaller_cutoff h hm)] with i ht hs hr' hi' G hg
  by_cases hvG : Root.valid (B i) (M i) G
  · by_cases hcut : G ∈ Large.expunge (u i) (B i) (M i) (w i/2)
    · exact mem_union_right _ (mem_union_left _ hcut)
    by_cases hbad : G ∈ bad i
    · exact mem_union_right _ (mem_union_right _ (mem_union_left _ hbad))
    refine mem_union_right _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _,⟨hvG,hcut,hbad⟩,?_⟩)))
    have hu' := Nat.ceil_lt_add_one (show 0 ≤ Root.root (B i) (M i) G + w i by
      have hl := (Root.fits_Icc hi'.1 hi'.2.1 hvG.1).1.pos
      linarith only [hl,hs])
    unfold upper
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    change (R i:ℝ) ≤ w i at hr'
    linarith only [hu',hr',ht,hs,(mem_filter.mp hg).2]
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hvG⟩)

#print axioms above_from_batches
end Response.Zigzag.Replica.Residue
