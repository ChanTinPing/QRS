module

public import Response.Zigzag.Cancellation
public import Response.Zigzag.HighWindow
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {u b : ℕ → ℕ} (h : Peak u b (4/3))
include h

theorem risk_rate : OrderAt u (fun i => risk (u i) (b i)) (-(5/3)) := by
  have hn := OrderAt.base h.large
  have hb := h.small
  have hr := hb.div hn
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have he := ((hn.mul (hb.nat 2)).mul (h.amount.mul (hr.nat 4))).add
    ((hc.mul (hb.nat 2)).mul (h.amount.mul (hr.nat 3))) h.large
  convert he using 1 <;> first | rfl | norm_num [max_def]

theorem coef_rate : OrderAt u (fun i => coef (u i) (b i)) (-(2/3)) := by
  convert h.amount.mul ((h.small.div (OrderAt.base h.large)).nat 2) using 1 <;> first | rfl | norm_num [max_def]

theorem toll_rate :
    OrderAt u (fun i => toll (u i) (b i) ((u i:ℝ)^(1.36:ℝ)) ((u i:ℝ)^(0.7:ℝ))) (1/30) := by
  have hn := OrderAt.base h.large
  have hw := hn.power 1.36
  have hd := hn.power 0.7
  have hb := h.small.nat 2
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have hr := Cover.subtotal_rate h (by decide : 2 ≤ 3) (le_refl 0)
  have he := (((hn.mul hb).add (hw.mul hb) h.large).mul (risk_rate h)).add
    ((hc.mul (((hn.mul hb).mul (coef_rate h)).add hd h.large)).mul hr) h.large
  convert he using 1 <;> first | rfl | norm_num [max_def]

theorem gap_rate :
    OrderAt u (fun i => gap (u i) (b i) ((u i:ℝ)^(-(0.3:ℝ))) ((u i:ℝ)^(0.2:ℝ))) (-0.8) := by
  have hn := OrderAt.base h.large
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have hc' := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have he := (((hc.mul (hn.power (-0.3))).mul (coef_rate h)).add
    ((hc'.mul (hn.power 0.2)).div hn) h.large).mul (h.small.nat 2)
  convert he using 1 <;> first | rfl | norm_num [max_def]
end Hazard

namespace Hazard
open Residue
variable {u b : ℕ → ℕ} (h : Peak u b (4/3))
include h
set_option maxRecDepth 4096 in
theorem ready {v : ℝ} {w : ℕ → ℝ} (hw : OrderAt u w v) (hv : 0.2 < v) :
    ∀ᶠ i in atTop, Ready (u i) (b i) ((u i:ℝ)^(-(0.3:ℝ))) ((u i:ℝ)^(-(0.85:ℝ)))
      (w i) ((u i:ℝ)^(0.2:ℝ)) ((u i:ℝ)^(1.36:ℝ)) ((u i:ℝ)^(0.7:ℝ)) := by
  have hn := OrderAt.base h.large
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have hc' := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4)
  have hr := hn.power (-0.3)
  have hz := hn.power (-0.85)
  have hs := hr.smaller (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 0.001)) h.large (by norm_num)
  have ht := hc'.smaller hw h.large (by linarith)
  have hp := ((toll_rate h).mul (hc.mul h.small)).smaller (hz.mul hn) h.large (by norm_num)
  have hm := ((coef_rate h).mul h.small).smaller (hr.div hc) h.large (by norm_num)
  have hl := ((hz.add (gap_rate h) h.large).add (hn.power (-0.82)) h.large).smaller
    (hw.div (hc'.mul hn)) h.large (by norm_num [max_def];linarith)
  have hd := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 0.0002)
  have hh := ((hz.add (rough_rate h (hn.power 1.36)) h.large).add (hn.power (-0.35)) h.large).smaller
    (hd.mul hr) h.large (by norm_num [max_def])
  filter_upwards [Cover.starts h,Cover.falling h,h.big.eventually (eventually_ge_atTop 50),
    hs,ht,hp,hm,hl,hh] with i hi hi' hb hs ht hp hm hl hh
  exact ⟨hi,hi',by exact_mod_cast hb,by positivity,hs.le,by positivity,ht.le,by positivity,
    hp.le,hm.le,hl.le,hh.le⟩
end Hazard

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Hazard
open Residue
variable {u b m : ℕ → ℕ} (h : Peak u b (4/3))
include h
theorem critical_irregular {v : ℝ} {w : ℕ → ℝ} (hw : OrderAt u w v) (hv : 0.2 < v)
    (hm : ∀ᶠ i in atTop, 1000*m i*(b i+1) ≤ u i) :
    rare (u := u) fun i => irregular (u i) (b i) (m i) (w i) := by
  have hn := OrderAt.base h.large
  have hl := Short.uniform h (by norm_num) le_rfl
  have ht := Cover.no_tails h (by norm_num) le_rfl
  have he := Uniform.residual h rfl (by norm_num : (0:ℝ) < 1/30)
  rw [show (1:ℝ)/6+1/30 = 0.2 from by norm_num] at he
  have hc := count_tail h (hn.power 1.36) (by norm_num)
  have hd := dirt_rare h (by norm_num) le_rfl (by norm_num : 2*(4/3:ℝ)-2 < 0.7)
  refine rare.sub ((((hl.add ht).add he).add hc).add hd) ?_
  filter_upwards [ready h hw hv,hm] with i hi hm'
  intro G hG
  by_contra hg
  simp only [mem_union,not_or] at hg
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ := hg
  have h₁ : (count (b i) G:ℝ) ≤ (u i:ℝ)^(1.36:ℝ) := by
    by_contra! h'
    exact hd (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have h₂ : dirt (seen G (b i)) ≤ (u i:ℝ)^(0.7:ℝ) := by
    by_contra! h'
    exact he (mem_filter.mpr ⟨mem_univ _,h'⟩)
  apply (mem_filter.mp hG).2
  intro T _ U _ hp
  have hx : 949*u i ≤ 1000*(left T U).card := by
    have hu := (Nat.mul_le_mul_right (b i+1) (Nat.mul_le_mul_left 1000 hp.2.2.2.1)).trans hm'
    have hs : 20*T.card*b i ≤ u i := hp.2.1
    rw [mul_assoc] at hu hs
    rw [left,card_compl,Fintype.card_fin,card_union_of_disjoint hp.2.2.2.2,covered hp.1,covered hp.2.2.1]
    omega
  have h₃ := hi.good.size
  have := lower_le (by omega : 0 < u i) hi.size (by linarith [hi.target] : 0 ≤ w i) G (m i)
  exact control hi (G := G) ⟨ha,hb,hc,h₁,h₂⟩ hx (by omega)

theorem critical_lower {v d : ℝ} {w : ℕ → ℝ} (hw : OrderAt u w v) (hv : 0.2 < v) (hv' : v < 1)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (hm' : OrderAt u (fun i => (m i:ℝ)) d)
    (hd : 1/3 < d) (hd' : d < 1) :
    rare (u := u) fun i => below (u i) (b i) (m i) (w i) := by
  have hc := OrderAt.fixed h.large (by norm_num : (0:ℝ)<1000)
  have ht := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  have hs := ((hc.mul hm').mul ht).smaller (OrderAt.base h.large) h.large (by simp;linarith)
  have he := critical_irregular (m := m) h hw hv (hs.mono fun i hi => by exact_mod_cast hi.le)
  refine rare.sub ((transition_bound h (by norm_num) le_rfl hw (by linarith) hv'
    hm hm' (by linarith)).add he) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ irregular (u i) (b i) (m i) (w i)
  · exact mem_union_right _ hh
  exact mem_union_left _ (mem_sdiff.mpr ⟨hG,hh⟩)
end Hazard
#print axioms Hazard.critical_lower

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Root
open Residue
variable {u b : ℕ → ℕ} {a : ℝ}

def layer (u : ℕ → ℕ) (a : ℝ) (i : ℕ) :=
  if a = 4/3 then ⌊Real.sqrt (u i)⌋₊ else 0

theorem layer_fit (u : ℕ → ℕ) (a : ℝ) : ∀ᶠ i in atTop, (layer u a i)^2 ≤ u i := by
  refine Eventually.of_forall fun i => ?_
  unfold layer
  split
  · have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _) (Nat.floor_le
      (Real.sqrt_nonneg (u i))) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hh
    exact_mod_cast hh
  simp

theorem layer_rate (hu : Tendsto u atTop atTop) :
    OrderAt u (fun i => (layer u (4/3) i:ℝ)) (1/2) := by
  have he := (OrderAt.base hu).power (1/2)
  rw [mul_one] at he
  simpa only [layer,ite_true,Real.sqrt_eq_rpow] using he.round_down (by norm_num) hu

theorem critical_side (h : Peak u b (4/3)) :
    rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
      (chi G:ℝ) ≤ root (b i) (layer u (4/3) i) G - (u i:ℝ)^(1/4:ℝ)) := by
  have hw := ((OrderAt.base h.large).power (1/4)).div
    (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  rw [mul_one,sub_zero] at hw
  refine rare.sub (Hazard.critical_lower h hw (by norm_num) (by norm_num)
    (layer_fit u (4/3)) (layer_rate h.large) (by norm_num) (by norm_num)) ?_
  refine Eventually.of_forall fun i G hG => ?_
  exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hG).2]⟩

theorem lower_side (h : Peak u b a) (ha : 1 ≤ a) (ha' : a ≤ 4/3) :
    ∃ v : ℝ, v < 1-a/2 ∧ rare (u := u) fun i => univ.filter (fun G : Graph (u i) =>
      (chi G:ℝ) ≤ root (b i) (layer u a i) G - (u i:ℝ)^v) := by
  rcases ha'.eq_or_lt with he|he
  · subst a
    exact ⟨1/4,by norm_num,critical_side h⟩
  simpa only [layer,ite_eq_right he.ne] using single_side h ha he

theorem of_above (h : Peak u b a) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hu : Above u b (layer u a) a) : Comparison u b (layer u a) a := by
  obtain ⟨v,hv,hl⟩ := lower_side h ha ha'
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
#print axioms Root.critical_side
#print axioms Root.lower_side
#print axioms Root.of_above

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

def AboveComparison : Prop :=
  (∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ p ∈ Set.Icc (0:ℝ) (1/3),
    Tendsto (phase ∘ u) atTop (𝓝 p) →
      Root.Above u (fun i => cap (u i)-1) (Root.layer u (1+p)) (1+p)) ∧
  (∀ u : ℕ → ℕ, Tendsto u atTop atTop → Tendsto (phase ∘ u) atTop (𝓝 1) →
    Root.Above u (cap ∘ u) (fun _ => 0) 1)

theorem of_three (hu : AboveComparison) (he : ExchangeComparison)
    (hs : SingleComparison) : Conjecture10 := by
  refine of_comparisons ?_ ?_ he hs
  · intro u h p hp ht
    have hh := peak_previous h ht
    have hx : 1 ≤ 1+p := by linarith [hp.1]
    have hy : 1+p ≤ 4/3 := by linarith [hp.2]
    have hc := Root.of_above hh hx hy (hu.1 u h p hp ht)
    exact ⟨Root.layer u (1+p),Root.layer_fit u _,Root.transfer hh hx hy (Root.layer_fit u _) hc⟩
  intro u h ht
  have hh := High.peak h ht
  exact Root.endpoint hh (Root.single_of_above hh le_rfl (by norm_num) (hu.2 u h ht))
#print axioms of_three

end Response.Zigzag.Replica
end
