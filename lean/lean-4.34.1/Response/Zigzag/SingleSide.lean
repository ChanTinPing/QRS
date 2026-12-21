module

public import Response.Zigzag.Pairs
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ} {G : Graph n} {r w t : ℝ}

theorem lower_le (hn : 0 < n) (hb : 50 ≤ b) (ht : 0 ≤ t) (G : Graph n) (m : ℕ) :
    lower b m t G ≤ n := by
  apply Nat.floor_le_of_le
  refine le_trans (sub_le_self _ ht) ?_
  unfold Root.root
  split
  · rename_i he
    have hh := Root.fits_Icc hn hb he.choose_spec.1
    have h' : (50:ℝ) ≤ b := by exact_mod_cast hb
    nlinarith [hh.2,hh.1.pos]
  exact Nat.cast_nonneg _

theorem regular_all (hn : 0 < n) (hb : 50 ≤ b) (hm : 1000*m*(b+1) ≤ n)
    (hr : 0 ≤ r) (hr' : r ≤ 0.001) (ht : 4 ≤ t) (hy : (seen G b).card ≤ w)
    (hl : Slots.rough n b w + (n:ℝ)^(-(0.82:ℝ)) ≤ t/(4*n))
    (hh : Slots.rough n b w + (n:ℝ)^(-(0.35:ℝ)) ≤ 0.0009*r)
    (ha : G ∉ Short.fail n b) (hc : G ∉ Cover.tails n b) :
    regular b m (lower b m t G) (t/2) G := by
  intro T _ U _ h
  have hx : 949*n ≤ 1000*(left T U).card := by
    have hu := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 1000 h.2.2.2.1)).trans hm
    have hs : 20*T.card*b ≤ n := h.2.1
    rw [mul_assoc] at hu hs
    rw [left,card_compl,Fintype.card_fin,card_union_of_disjoint h.2.2.2.2,covered h.1,covered h.2.2.1]
    omega
  have := lower_le hn hb (by linarith : 0 ≤ t) G m
  exact Slots.residual_control hn hx (by omega) hr hr' ht hy hl hh ha hc
end Residue

namespace Residue
variable {u b m : ℕ → ℕ} {a v d : ℝ} {w t : ℕ → ℝ} (h : Peak u b a)

include h
theorem rough_rate (hw : OrderAt u w d) :
    OrderAt u (fun i => Slots.rough (u i) (b i) (w i)) (d-2) := by
  have hc := OrderAt.fixed h.large (show 0 < exp 3*2 by positivity)
  have he := (hw.mul (h.small.nat 2)).mul ((h.small.nat 2).mul ((hc.div (OrderAt.base h.large)).nat 2))
  push_cast at he
  rw [show d-2 = d+2*0 + (2*0 + 2*(0-1)) from by ring]
  exact he

theorem rough_slack (hw : OrderAt u w d) (hd : d < v+1) (hv : 0.18 < v) (hv' : v ≤ 0.5)
    (ht : OrderAt u t v) :
    ∀ᶠ i in atTop, Slots.rough (u i) (b i) (w i) + (u i:ℝ)^(-(0.82:ℝ)) ≤ t i/(4*u i) ∧
      Slots.rough (u i) (b i) (w i) + (u i:ℝ)^(-(0.35:ℝ)) ≤ 0.0009*(u i:ℝ)^(-(0.3:ℝ)) := by
  have hn := OrderAt.base h.large
  have ho := rough_rate h hw
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have hc' := OrderAt.fixed h.large (by norm_num : (0:ℝ)<0.0009)
  have hl := (ho.add (hn.power (-0.82)) h.large).smaller (ht.div (hc.mul hn)) h.large
    (max_lt (by linarith) (by linarith))
  have hh := (ho.add (hn.power (-0.35)) h.large).smaller (hc'.mul (hn.power (-0.3))) h.large
    (max_lt (by linarith) (by linarith))
  filter_upwards [hl,hh] with i hi hi'
  exact ⟨hi.le,hi'.le⟩
end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {u b m : ℕ → ℕ} {a v d : ℝ} {w : ℕ → ℝ} (h : Peak u b a)

include h
theorem irregular_rare (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hw : OrderAt u w v)
    (hv : a-1 < v) (hv' : 0.18 < v) (hu : v ≤ 0.5)
    (hm : ∀ᶠ i in atTop, 1000*m i*(b i+1) ≤ u i) :
    rare (u := u) fun i => irregular (u i) (b i) (m i) (w i) := by
  let d := (a+v+1)/2
  have hd : a < d := by unfold d;linarith
  have hd' : d < v+1 := by unfold d;linarith
  have hn := OrderAt.base h.large
  have hd'' := hn.power d
  rw [mul_one] at hd''
  have hs := rough_slack h hd'' hd' hv' hu hw
  have hr := hn.power (-0.3)
  have he := hr.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 0.001)) h.large (by norm_num)
  have ht := (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4)).smaller hw h.large (by linarith)
  refine rare.sub (((Short.uniform h ha ha').add (Cover.no_tails h ha ha')).add
    (count_tail h hd'' hd)) ?_
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop 50),hm,hs,hr.pos,he,ht] with i hi hb hm' hs' hr' he' ht'
  intro G hG
  by_contra hg
  simp only [mem_union,not_or] at hg
  have hc : (count (b i) G:ℝ) ≤ (u i:ℝ)^d := by
    by_contra! h'
    exact hg.2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  exact (mem_filter.mp hG).2 (regular_all hi (by exact_mod_cast hb) hm' hr'.le he'.le ht'.le
    hc hs'.1 hs'.2 hg.1.1 hg.1.2)

theorem lower_single (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hw : OrderAt u w v)
    (hv : a-1 < v) (hv' : 0.18 < v) (hu : v ≤ 0.5) :
    rare (u := u) fun i => below (u i) (b i) 0 (w i) := by
  have hm : ∀ᶠ i in atTop, 1000*0*(b i+1) ≤ u i := Eventually.of_forall fun _ => by simp
  have he := irregular_rare (m := fun _ => 0) h ha ha' hw hv hv' hu hm
  refine rare.sub ((single_bound h ha ha' hw hv (by linarith)).add he) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ irregular (u i) (b i) 0 (w i)
  · exact mem_union_right _ hh
  exact mem_union_left _ (mem_sdiff.mpr ⟨hG,hh⟩)

theorem lower_mixed (ha : 1 ≤ a) (ha' : a ≤ 4/3) (hw : OrderAt u w v)
    (hv : a-1 < v) (hv' : 0.18 < v) (hu : v ≤ 0.5)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (hm' : OrderAt u (fun i => (m i:ℝ)) d)
    (hd : a-1 < d) (hd' : d < 1) :
    rare (u := u) fun i => below (u i) (b i) (m i) (w i) := by
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)
  have ht := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  have hs := ((hc.mul hm').mul ht).smaller (OrderAt.base h.large) h.large (by simp;linarith)
  have he := irregular_rare (m := m) h ha ha' hw hv hv' hu (hs.mono fun i hi => by exact_mod_cast hi.le)
  refine rare.sub ((transition_bound h ha ha' hw (by linarith) (by linarith) hm hm' hd).add he) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ irregular (u i) (b i) (m i) (w i)
  · exact mem_union_right _ hh
  exact mem_union_left _ (mem_sdiff.mpr ⟨hG,hh⟩)
end Residue
#print axioms Residue.lower_single
#print axioms Residue.lower_mixed

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Residue
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

def Above (u b m : ℕ → ℕ) (a : ℝ) :=
  ∃ v : ℝ, v < 1-a/2 ∧ rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
    root (b i) (m i) G + (u i:ℝ)^v < chi G)

include h
theorem single_side (ha : 1 ≤ a) (ha' : a < 4/3) :
    ∃ v : ℝ, v < 1-a/2 ∧ rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
      (chi G:ℝ) ≤ root (b i) 0 G - (u i:ℝ)^v) := by
  let v := (max (a-1) 0.18 + (1-a/2))/2
  have he : max (a-1) 0.18 < 1-a/2 := max_lt (by linarith) (by linarith)
  have he' : max (a-1) 0.18 < v := by unfold v;linarith
  have hv : v < 1-a/2 := by unfold v;linarith
  have hw := ((OrderAt.base h.large).power v).div
    (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  rw [mul_one,sub_zero] at hw
  refine ⟨v,hv,rare.sub (lower_single h ha ha'.le hw (max_lt_iff.mp he').1
    (max_lt_iff.mp he').2 (by linarith)) ?_⟩
  refine Eventually.of_forall fun i G hG => ?_
  exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hG).2]⟩

theorem single_of_above (ha : 1 ≤ a) (ha' : a < 4/3)
    (hu : Above u b (fun _ => 0) a) : Comparison u b (fun _ => 0) a := by
  obtain ⟨v,hv,hl⟩ := single_side h ha ha'
  obtain ⟨w,hw,hh⟩ := hu
  refine ⟨max v w,max_lt hv hw,rare.sub (hl.add hh) ?_⟩
  filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with i hi
  have hn : (1:ℝ) ≤ u i := by exact_mod_cast hi
  intro G hG
  have he := (mem_filter.mp hG).2
  rcases lt_abs.mp he with h₁|h₁
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by
      linarith [Real.rpow_le_rpow_of_exponent_le hn (le_max_right v w)]⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by
    linarith [Real.rpow_le_rpow_of_exponent_le hn (le_max_left v w)]⟩)
end Root
#print axioms Root.single_side
#print axioms Root.single_of_above

end Response.Zigzag.Replica
end
