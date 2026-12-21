module

public import ZigzagProfileGap
@[expose] public section

/-! Reduce the entire low side to the fibre estimate with a prepared
family. The colours and the matching family may depend on the observed graph. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {u B M R : ℕ → ℕ} {n b k m : ℕ} {a v : ℝ} {E : ℕ → ℝ}

theorem tiny_layer (h : Peak u B a) (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i) :
    ∀ᶠ i in atTop, 10000*M i*(B i+1) ≤ u i := by
  have h1 := OrderAt.fixed h.large zero_lt_one
  have hb := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<10000)).mul
    (h.small.add h1 h.large)).nat 2
  filter_upwards [hm,hb.smaller (OrderAt.base h.large) h.large (by norm_num)] with i hm' ht
  have hs : (10000*(B i+1))^2 ≤ u i := by exact_mod_cast ht.le
  have he := Nat.mul_le_mul hs hm'
  rw [← mul_pow,← sq] at he
  rw [show 10000*M i*(B i+1) = 10000*(B i+1)*M i by ring]
  exact le_of_not_gt fun hh => he.not_gt (Nat.pow_lt_pow_left hh (by decide))

def Succeeds (G : Graph n) (b m r : ℕ) (w ε : ℝ) :=
  ∀ k : ℕ, narrow n b k → ∀ q, (batch G b m q).Nonempty →
    Prepared G b m k q w false →
    (((fibre (seen G b)).filter (fun H => k+r < chi H)).card : ℝ) ≤
      (fibre (seen G b)).card * ε

theorem above_prepared (h : Peak u B a) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hm : ∀ᶠ i in atTop, (M i)^2 ≤ u i)
    (hv : 0.15 ≤ v) (hv' : v < 1-a/2)
    (hr : ∀ᶠ i in atTop, (R i:ℝ) ≤ (u i:ℝ)^v)
    (he : Tendsto E atTop (𝓝 0)) (hnn : ∀ᶠ i in atTop, 0 ≤ E i)
    (bad : ∀ i, Finset (Graph (u i))) (hb : rare bad)
    (hf : ∀ᶠ i in atTop, ∀ G : Graph (u i), G ∉ bad i →
      Succeeds G (B i) (M i) (R i) ((u i:ℝ)^v/2) (E i)) :
    Root.Above u B M a := by
  have ht := typical h ha'
  have hg : rare (u:=u) (fun i => Root.errorSet (u i) (B i) (M i) a 0.0005) :=
    Root.gap_window h ha ha' hm (by norm_num)
  have hw := (OrderAt.base h.large).power v
  have hs := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2000)).mul
    (hw.add (OrderAt.fixed h.large zero_lt_one) h.large)).mul (h.small.nat 2)
  have hx := hs.smaller (OrderAt.base h.large) h.large (by rw [max_eq_left (show 0 ≤ v*1 by linarith)]; norm_num; linarith)
  refine above_from_batches h ha ha' hm hv hv' hr he hnn _ (hb.add (ht.add hg)) ?_
  filter_upwards [hf,h.large.eventually (eventually_gt_atTop 0),tiny_layer h hm,
    costs h (show 0 < v by linarith),hw.pos,hx] with i hf' hn hm' hc hp hx' G hG hg' k he' hk q hq
  simp only [mem_union,not_or] at hG
  apply hf' G hG.1 k hk q hq.1
  have ht' : ¬tooMany (B i) G := fun h' => hG.2.1 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  rw [show 2*((u i:ℝ)^v/2) = (u i:ℝ)^v by ring] at he'
  exact prepare_lower hc ha ha' hm' hk hq ht'
    (gap_drift hn hk.1.size hg' hp.le hx'.le hk he' hG.2.2)

#print axioms above_prepared
end Response.Zigzag.Replica.Profile
