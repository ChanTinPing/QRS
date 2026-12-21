module

public import Response.Zigzag.MixedWindow
public import Response.Zigzag.Linear
public import Response.Zigzag.Endpoint
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace High
variable {n b k : ℕ}

def root (n b : ℕ) := √(expected n b)

def deviation (n b : ℕ) (u : ℝ) :=
  univ.filter (fun G : Graph n => u*root n b < |(count b G:ℝ) - expected n b|)

theorem deviation_bound {u : ℝ} (hu : 0 < u) (hn : b ≤ n)
    (hp : (∑ s : Label n b, ∑ t, overlap s t) ≤
      (n.choose b:ℝ) * (2 * (2:ℝ)^(b.choose 2))) :
    fraction (deviation n b u) ≤ 2/u^2 := by
  have hm : 0 < expected n b := by have := Nat.choose_pos hn; unfold expected; positivity
  let D := (2:ℝ)^(b.choose 2)
  have hd : 0 < D := by unfold D;positivity
  have hx : (deviation n b u).card * (D*(u*root n b))^2 ≤
      Fintype.card (Graph n) * ((n.choose b:ℝ)*(2*D)) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (Fintype.card (Graph n):ℝ)))
    rw [← variance]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (deviation n b u)) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro G hG
    rw [← sq_abs (D * ((count b G:ℝ) - expected n b)),abs_mul,abs_of_pos hd]
    apply pow_le_pow_left₀ (by unfold root;positivity)
    exact mul_le_mul_of_nonneg_left (mem_filter.mp hG).2.le hd.le
  rw [mul_pow,mul_pow,root,Real.sq_sqrt hm.le,expected] at hx
  have hn' : 0 < (n.choose b:ℝ) := by exact_mod_cast Nat.choose_pos hn
  change _ * (D^2 * (u^2 * ((n.choose b:ℝ) / D))) ≤ _ at hx
  rw [fraction,div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp at hx
  linarith

variable {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h

theorem root_rate : OrderAt u (fun i => root (u i) (j i)) (a/2) := by
  simpa only [root,Real.sqrt_eq_rpow,show (1/2:ℝ)*a=a/2 by ring] using h.amount.power (1/2)

theorem tail (ha : a ≤ 3/2) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    Tendsto (fun i => fraction (deviation (u i) (j i) (v i))) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x := (2:ℝ))).div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hv)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [h.lt,h.sharp_pairs ha,hv.eventually (eventually_gt_atTop 0)] with i hi hp hu
  exact deviation_bound hu hi.le hp
end High

namespace High
variable {u j : ℕ → ℕ} {a : ℝ} (h : Peak u j a)
include h
theorem anti (ha : a ≤ 3/2) (ha' : 0 < a) (k : ℕ → ℕ) (r z t : ℕ → ℝ)
    (hr : ∀ᶠ i in atTop, 0 ≤ r i) (ht : ∀ᶠ i in atTop, 0 ≤ t i)
    (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => fraction (hits (linear (n := u i) (j i) (k i) (r i)) univ
      (z i) (t i * root (u i) (j i)))) atTop (𝓝 0) := by
  apply h.linear_anti ha k r z _
    hr (by filter_upwards [ht] with i hi; unfold root;positivity)
  have he := ((OrderAt.fixed h.large zero_lt_one).div (root_rate h)).zero h.large (by linarith)
  have hh := (hl.add he).pow 2
  rw [zero_add,zero_pow (by decide : 2 ≠ 0)] at hh
  apply hh.congr'
  filter_upwards [(root_rate h).pos,h.amount.pos] with i hi hp
  have hx : root (u i) (j i)^2 = expected (u i) (j i) := Real.sq_sqrt hp.le
  rw [← hx]
  field_simp
end High

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace High
variable {n b k : ℕ} {d e z t y r w : ℝ} {G : Graph n}

def scale (n b k : ℕ) (d e : ℝ) := max (d*root n b) (e*root n k)

def miss (n b k : ℕ) (d e z r : ℝ) :=
  univ.filter (fun G : Graph n => r < |(chi G:ℝ) + d*count b G + e*count k G - z|)

def centre (n b k : ℕ) (d e z : ℝ) := z - d*expected n b - e*expected n k

theorem upper_point (hd : 0 ≤ d) (he : 0 ≤ e)
    (ht : 0 ≤ t) (hG : G ∉ miss n b k d e z r)
    (hb : G ∉ deviation n b t) (hk : G ∉ deviation n k t) :
    |(chi G:ℝ) - centre n b k d e z| ≤ r + 2*t*scale n b k d e := by
  simp only [miss,deviation,mem_filter,mem_univ,true_and,not_lt,abs_le] at hG hb hk
  have hh := mul_le_mul_of_nonneg_left (le_max_left (d*root n b) (e*root n k)) ht
  have hh' := mul_le_mul_of_nonneg_left (le_max_right (d*root n b) (e*root n k)) ht
  rw [centre,scale,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hb.1 hd,mul_le_mul_of_nonneg_left hb.2 hd,
    mul_le_mul_of_nonneg_left hk.1 he,mul_le_mul_of_nonneg_left hk.2 he]

theorem upper_bound (hd : 0 ≤ d) (he : 0 ≤ e) (ht : 0 ≤ t) (hw : r+2*t*scale n b k d e ≤ w) :
    1- (fraction (miss n b k d e z r) + (fraction (deviation n b t)+fraction (deviation n k t))) ≤
      prob n (fun x => |x-centre n b k d e z| ≤ w) := by
  have hh : prob n (fun x => ¬|x-centre n b k d e z| ≤ w) ≤
      fraction (miss n b k d e z r) + (fraction (deviation n b t)+fraction (deviation n k t)) := by
    apply le_trans _ (add_le_add le_rfl (union_bound (Subset.refl (deviation n b t ∪ deviation n k t))))
    apply le_trans _ (union_bound (Subset.refl _))
    apply Mixed.sub_bound
    intro G hG
    by_contra hn
    simp only [mem_union,not_or] at hn
    exact hG ((upper_point hd he ht hn.1 hn.2.1 hn.2.2).trans hw)
  linarith [complement n (fun x => |x-centre n b k d e z| ≤ w)]
end High

namespace High
variable {n b k : ℕ} {d e z t y r w : ℝ} {G : Graph n}

def interval (n b k : ℕ) (d e z r y w t : ℝ) :=
  hits (linear (n := n) b k (e/d)) univ ((z-y-w-r)/d) (t*root n b)

theorem low_point (hd : 0 < d) (ht : t*(d*root n b) = w+2*r)
    (hx : |(chi G:ℝ) + d*count b G + e*count k G - z| ≤ r)
    (hy : (chi G:ℝ) ∈ Set.Icc y (y+w)) :
    G ∈ interval n b k d e z r y w t := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have he : d * linear b k (e/d) G = d*count b G + e*count k G := by
    unfold linear
    field_simp
  rw [abs_le] at hx
  obtain ⟨hl,hu⟩ := hy
  constructor
  · rw [div_le_iff₀ hd,mul_comm,he]
    linarith
  apply le_of_mul_le_mul_left _ hd
  rw [he,mul_add,mul_div_cancel₀ _ hd.ne']
  linarith

theorem low_bound (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : 0 < scale n b k d e) (ht : t*scale n b k d e = w+2*r) :
    prob n (fun x => x ∈ Set.Icc y (y+w)) ≤ fraction (miss n b k d e z r) +
      (fraction (interval n b k d e z r y w t) + fraction (interval n k b e d z r y w t)) := by
  apply le_trans _ (add_le_add le_rfl (union_bound (Subset.refl
    (interval n b k d e z r y w t ∪ interval n k b e d z r y w t))))
  apply le_trans _ (union_bound (Subset.refl _))
  apply Mixed.sub_bound
  intro G hG
  rw [mem_union,mem_union]
  by_cases hm : G ∈ miss n b k d e z r
  · exact .inl hm
  simp only [miss,mem_filter,mem_univ,true_and,not_lt] at hm
  right
  unfold scale at hs ht
  rcases le_total (e*root n k) (d*root n b) with h|h
  · rw [max_eq_left h] at hs ht
    have hh : 0 < d := lt_of_le_of_ne hd (by intro hz; rw [← hz,zero_mul] at hs;exact lt_irrefl _ hs)
    exact .inl (low_point hh ht hm hG)
  rw [max_eq_right h] at hs ht
  have hh : 0 < e := lt_of_le_of_ne he (by intro hz; rw [← hz,zero_mul] at hs;exact lt_irrefl _ hs)
  rw [add_right_comm (chi G:ℝ)] at hm
  exact .inr (low_point hh ht hm hG)
end High

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace High
variable {u b k : ℕ → ℕ} {a p q : ℝ} {d e z r : ℕ → ℝ}

structure Approx (u b k : ℕ → ℕ) (p : ℝ) (d e z r : ℕ → ℝ) : Prop where
  sign : ∀ᶠ i in atTop, 0 ≤ d i ∧ 0 ≤ e i ∧ 0 ≤ r i
  width : OrderAt u (fun i => scale (u i) (b i) (k i) (d i) (e i)) (zig p)
  error : Tendsto (fun i => r i / scale (u i) (b i) (k i) (d i) (e i)) atTop (𝓝 0)
  good : Tendsto (fun i => fraction (miss (u i) (b i) (k i) (d i) (e i) (z i) (r i))) atTop (𝓝 0)

def Comparison (u b k : ℕ → ℕ) (p : ℝ) := ∃ d e z r, Approx u b k p d e z r

theorem upper (h : Peak u b a) (h' : Peak u k q) (ha : a ≤ 3/2) (hq : q ≤ 3/2)
    (hc : Approx u b k p d e z r) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℕ → ℝ, Tendsto (fun i => prob (u i)
      (fun x => |x-c i| ≤ (u i:ℝ)^(zig p+s))) atTop (𝓝 1) := by
  let c i := centre (u i) (b i) (k i) (d i) (e i) (z i)
  let t i := (u i:ℝ)^(s/2)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < s/2)).comp (tendsto_natCast_atTop_atTop.comp h.large)
  have hw := (OrderAt.base h.large).power (zig p+s)
  have ht' := (OrderAt.base h.large).power (s/2)
  have h2 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)
  have hx := ((OrderAt.fixed h.large zero_lt_one).add (h2.mul ht') h.large).mul hc.width
  have hh := hx.smaller hw h.large (by
    simp only [mul_one,zero_add];rw [max_eq_right (by linarith : (0:ℝ) ≤ s/2)];linarith)
  have hu := hc.good.add ((tail h ha ht).add (tail h' hq ht))
  have hz := (tendsto_const_nhds (x := (1:ℝ))).sub hu
  rw [zero_add,zero_add,sub_zero] at hz
  refine ⟨c,tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le _)⟩
  filter_upwards [hc.sign,hc.width.pos,hc.error.eventually (gt_mem_nhds zero_lt_one),
    ht.eventually (eventually_gt_atTop 0),hh] with i hi hp he ht'' hh'
  apply upper_bound hi.1 hi.2.1 ht''.le
  rw [div_lt_one hp] at he
  unfold t
  linarith
end High

namespace High
variable {u b k : ℕ → ℕ} {a p q : ℝ} {d e z r : ℕ → ℝ}

theorem lower (h : Peak u b a) (h' : Peak u k q) (ha : a ≤ 3/2) (hq : q ≤ 3/2)
    (ha' : 0 < a) (hq' : 0 < q) (hc : Approx u b k p d e z r) {s : ℝ} (hs : 0 < s) (y : ℕ → ℝ) :
    Tendsto (fun i => prob (u i) (fun x => x ∈ Set.Icc (y i) (y i+(u i:ℝ)^(zig p-s)))) atTop (𝓝 0) := by
  let w i := (u i:ℝ)^(zig p-s)
  let t i := (w i + 2*r i) / scale (u i) (b i) (k i) (d i) (e i)
  have hw := (OrderAt.base h.large).power (zig p-s)
  have ht : Tendsto t atTop (𝓝 0) := by
    have hh := ((hw.div hc.width).zero h.large (by linarith)).add (hc.error.const_mul 2)
    rw [mul_zero,zero_add] at hh
    apply hh.congr
    intro i
    unfold t w
    rw [add_div,mul_div_assoc]
  have hn : ∀ᶠ i in atTop, 0 ≤ t i := by
    filter_upwards [hc.sign,hc.width.pos,hw.pos] with i hi hp he
    have := hi.2.2
    unfold t w;positivity
  let l i := z i-y i-w i-r i
  have hh := anti h ha ha' k (fun i => e i/d i) (fun i => l i/d i) t
    (hc.sign.mono fun _ hi => div_nonneg hi.2.1 hi.1) hn ht
  have hh' := anti h' hq hq' b (fun i => d i/e i) (fun i => l i/e i) t
    (hc.sign.mono fun _ hi => div_nonneg hi.1 hi.2.1) hn ht
  have he := hc.good.add (hh.add hh')
  rw [zero_add,zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => prob_nonneg _
  filter_upwards [hc.sign,hc.width.pos] with i hi hp
  exact low_bound hi.1 hi.2.1 hp (div_mul_cancel₀ _ hp.ne')

theorem window (h : Peak u b a) (h' : Peak u k q) (ha : a ≤ 3/2) (hq : q ≤ 3/2)
    (ha' : 0 < a) (hq' : 0 < q) (hc : Comparison u b k p) : LocalWindow u p := by
  obtain ⟨_,_,_,_,hc⟩ := hc
  exact fun _ hs => ⟨upper h h' ha hq hc hs,lower h h' ha hq ha' hq' hc hs⟩
end High

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace High
variable {u : ℕ → ℕ} {p : ℝ}

theorem peak (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p)) :
    Peak u (cap ∘ u) p := ⟨hu,cap_by_log.comp hu,cap_amount hu hp⟩

theorem exchange (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p))
    (hl : 1/3 < p) (hr : p ≤ 1/2)
    (hc : Comparison u (cap ∘ u) (fun i => cap (u i)-1) p) : LocalWindow u p :=
  window (peak hu hp) (peak_previous hu hp) (by linarith) (by linarith)
    (by linarith) (by linarith) hc

theorem single (hu : Tendsto u atTop atTop) (hp : Tendsto (phase ∘ u) atTop (𝓝 p))
    (hl : 1/2 < p) (hr : p < 1)
    (hc : Comparison u (cap ∘ u) (cap ∘ u) p) : LocalWindow u p :=
  window (peak hu hp) (peak hu hp) (by linarith) (by linarith)
    (by linarith) (by linarith) hc
end High

def LowComparison : Prop := ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ p ∈ Set.Icc (0:ℝ) (1/3),
    Tendsto (phase ∘ u) atTop (𝓝 p) →
    ∃ m : ℕ → ℕ, (∀ᶠ i in atTop, (m i)^2 ≤ u i) ∧
      Tilt.MixedComparison u (fun i => cap (u i)-1) m (1+p)

def RightComparison : Prop := ∀ u : ℕ → ℕ, Tendsto u atTop atTop →
    Tendsto (phase ∘ u) atTop (𝓝 1) → Tilt.Comparison u (cap ∘ u)

def ExchangeComparison : Prop := ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ p ∈ Set.Ioc (1/3:ℝ) (1/2),
    Tendsto (phase ∘ u) atTop (𝓝 p) →
    High.Comparison u (cap ∘ u) (fun i => cap (u i)-1) p

def SingleComparison : Prop := ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ p ∈ Set.Ioo (1/2:ℝ) 1,
    Tendsto (phase ∘ u) atTop (𝓝 p) → High.Comparison u (cap ∘ u) (cap ∘ u) p

theorem of_comparisons (hl : LowComparison) (hr : RightComparison)
    (he : ExchangeComparison) (hs : SingleComparison) : Conjecture10 := by
  apply of_phases
  intro u hu p hp ht
  rcases le_or_gt p (1/3) with h|h
  · obtain ⟨m,hm,hc⟩ := hl u hu p ⟨hp.1,h⟩ ht
    exact Mixed.low_phase hu ht hp.1 h hm hc
  rcases le_or_gt p (1/2) with h'|h'
  · exact High.exchange hu ht h h' (he u hu p ⟨h,h'⟩ ht)
  rcases hp.2.eq_or_lt with h1|h1
  · subst p
    exact Tilt.right hu ht (hr u hu ht)
  exact High.single hu ht h' h1 (hs u hu p ⟨h',h1⟩ ht)

#print axioms Response.Zigzag.Replica.of_comparisons

end Response.Zigzag.Replica
end
