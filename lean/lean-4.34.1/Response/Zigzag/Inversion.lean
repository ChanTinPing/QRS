module

public import Response.Zigzag.Menu
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
open Tilt
variable {n a b : ℕ} {e z y w r M : ℝ} {G H : Graph n}

def outside (n a b : ℕ) (e z r : ℝ) :=
  univ.filter (fun G : Graph n => ¬(narrow n a (chi G) ∧ |score a b e z (chi G) G| ≤ r))

def event (n a b : ℕ) (e z M r w : ℝ) :=
  outside n a b e z r ∪ far n a b e z (trim n a M) w

theorem pair (hn : 0 < n) (ha : 50 ≤ a) (hs : Mixed.steep n a)
    (hG : G ∉ event n a b e z M r w) (hH : H ∉ event n a b e z M r w)
    (hg : (chi G:ℝ) ≤ M) (hh : M ≤ chi H) :
    (chi H:ℝ)-chi G ≤ 2*(w+r) := by
  simp only [event,outside,far,mem_union,mem_filter,mem_univ,true_and,not_or,not_not,not_le] at hG hH
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hG
  obtain ⟨⟨h₄,h₅⟩,h₆⟩ := hH
  have ht := trim_ok hn ha M
  have hu : (chi G:ℝ) ≤ trim n a M := by
    have := trim_dist h₁ (chi G)
    rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at this
    exact this ▸ Mixed.trim_mono n a hg
  have hv : trim n a M ≤ (chi H:ℝ) := by
    have := trim_dist h₄ (chi H)
    rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at this
    exact this ▸ Mixed.trim_mono n a hh
  have h₇ := Mixed.rise h₁.1 ht.1 hs hu G
  have h₈ := Mixed.rise ht.1 h₄.1 hs hv H
  unfold score at *
  linarith [(abs_le.mp h₂).1,(abs_le.mp h₅).2,(abs_lt.mp h₃).2,(abs_lt.mp h₆).1]

theorem median_bound (hn : 0 < n) (ha : 50 ≤ a) (hs : Mixed.steep n a)
    (hmed : median n M) (hS : fraction (event n a b e z M r w) < 1/2) {t : ℝ}
    (ht : 2*(w+r) ≤ t) :
    1-fraction (event n a b e z M r w) ≤ prob n (fun x => |x-M| ≤ t) := by
  obtain ⟨G,hG,hg⟩ := Mixed.exist_good _ hmed.1 hS
  obtain ⟨H,hH,hh⟩ := Mixed.exist_good _ hmed.2 hS
  let p : ℝ → Prop := fun x => ¬|x-M| ≤ t
  have hx : prob n p ≤ fraction (event n a b e z M r w) := by
    apply Mixed.sub_bound
    intro X hX
    by_contra hx
    apply hX
    rw [abs_le]
    rcases le_total (chi X:ℝ) M with hl|hl
    · have h1 := pair hn ha hs hx hH hl hh
      constructor <;> linarith
    have h1 := pair hn ha hs hG hx hg hl
    constructor <;> linarith
  unfold p at hx
  linarith [complement n (fun x => |x-M| ≤ t)]

theorem anti_bound (hn : 0 < n) (ha : 50 ≤ a) (hs : 4*a ≤ n) :
    prob n (fun x => x ∈ Set.Icc y (y+w)) ≤ fraction (outside n a b e z r) +
      fraction (hits (score (n := n) a b e z (trim n a y)) univ
        (-(r+w*Tilt.slope n a)) (2*(r+w*Tilt.slope n a))) := by
  refine le_trans ?_ (union_bound (Subset.refl _))
  apply Mixed.sub_bound
  intro G hG
  by_cases hg : G ∈ outside n a b e z r
  · exact mem_union_left _ hg
  obtain ⟨hk,hh⟩ := not_not.mp (fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hl := lipschitz (trim_ok hn ha y).1 hk.1 hs G
  have hd : |trim n a y-chi G| ≤ w := (trim_dist hk y).trans
    (abs_le.mpr ⟨by linarith [hG.2],by linarith [hG.1,hG.2]⟩)
  have he := hl.trans (mul_le_mul_of_nonneg_right hd (slope_nn n a))
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
  unfold score at *
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,(abs_le.mp hh).1,(abs_le.mp hh).2]
end Menu

namespace Menu
open Residue
variable {u a b : ℕ → ℕ} {p q : ℝ} {e z r M : ℕ → ℝ}

structure Accuracy (u a b : ℕ → ℕ) (p : ℝ) (e z r : ℕ → ℝ) : Prop where
  rate : OrderAt u e (-p)
  nn : ∀ᶠ i in atTop, 0 ≤ r i
  err : Tendsto (fun i => r i / span (u i) (a i) (b i) (e i)) atTop (𝓝 0)
  good : rare (u := u) fun i => outside (u i) (a i) (b i) (e i) (z i) (r i)

theorem trimmed (ha : Peak u a p) (x : ℕ → ℝ) :
    ∀ᶠ i in atTop, Tilt.Bracket (u i) (a i) (Tilt.trim (u i) (a i) (x i)) := by
  filter_upwards [ha.large.eventually (eventually_gt_atTop 0),
    ha.big.eventually (eventually_ge_atTop 50)] with i hi hb
  exact (Tilt.trim_ok hi (by exact_mod_cast hb) _).1

theorem upper_side (ha : Peak u a p) (hb : Peak u b (1+p)) (hp : p < 1)
    (h : Accuracy u a b p e z r) (hM : ∀ i, median (u i) (M i))
    {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => prob (u i) (fun x => |x-M i| ≤ (u i:ℝ)^(zig p+s))) atTop (𝓝 1) := by
  let w i := (u i:ℝ)^(zig p+s/2)
  have hn := OrderAt.base ha.large
  have hw := hn.power (zig p+s/2)
  have hx := hn.power (zig p+s)
  have hh := concentrates ha hb hp h.rate (trimmed ha M) hw (by linarith) z
  have he := h.good.add hh
  have hu := (tendsto_const_nhds (x := (1:ℝ))).sub he
  rw [sub_zero] at hu
  have hd := (span_rate ha hb h.rate)
  have hy := ((OrderAt.fixed ha.large (by norm_num : (0:ℝ)<2)).mul (hw.add hd ha.large)).smaller
      hx ha.large (by rw [zero_add,max_lt_iff]; constructor <;> linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
  · filter_upwards [ha.large.eventually (eventually_gt_atTop 0),
      ha.big.eventually (eventually_ge_atTop 50),Mixed.eventual_steep ha,
      he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),hy,hd.pos,
      h.err.eventually (gt_mem_nhds zero_lt_one)] with i hi hb hs' hE hT hL hR
    exact median_bound hi (by exact_mod_cast hb) hs' (hM i) hE
      (by linarith [(div_lt_iff₀ hL).mp hR])
  exact Eventually.of_forall fun _ => prob_le _
end Menu

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Menu
open Residue
variable {u a b : ℕ → ℕ} {p q : ℝ} {e z r M : ℕ → ℝ}

theorem lower_side (ha : Peak u a p) (hb : Peak u b (1+p)) (hp : 0 < p) (hp' : p < 1)
    (h : Accuracy u a b p e z r) {s : ℝ} (hs : 0 < s) (y : ℕ → ℝ) :
    Tendsto (fun i => prob (u i) (fun x => x ∈ Set.Icc (y i) (y i+(u i:ℝ)^(zig p-s)))) atTop (𝓝 0) := by
  let w i := (u i:ℝ)^(zig p-s)
  let t i := r i+w i*Tilt.slope (u i) (a i)
  have hw := (OrderAt.base ha.large).power (zig p-s)
  have hx := ((hw.mul (Tilt.slow ha)).div (span_rate ha hb h.rate)).zero ha.large (by linarith)
  have hh := (h.err.add hx).const_mul 2
  rw [zero_add,mul_zero] at hh
  have ht := spread ha hb hp hp' h.rate (trimmed ha y) (w := fun i => 2*t i)
    (by filter_upwards [h.nn,hw.pos] with i hi hi';exact mul_nonneg (by norm_num) (add_nonneg hi (mul_nonneg hi'.le (Tilt.slope_nn _ _)))) (by
      apply hh.congr
      intro i
      unfold t w
      ring) z (fun i => -t i)
  have he := Tendsto.add h.good ht
  rw [zero_add] at he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => prob_nonneg _
  filter_upwards [ha.large.eventually (eventually_gt_atTop 0),
    ha.big.eventually (eventually_ge_atTop 50),Root.enough ha] with i hi hb hh
  exact anti_bound hi (by exact_mod_cast hb) (by nlinarith [show 50 ≤ a i by exact_mod_cast hb])

def Comparison (u a b : ℕ → ℕ) (p : ℝ) :=
  ∃ e z r, Accuracy u a b p e z r

theorem window (ha : Peak u a p) (hb : Peak u b (1+p)) (hp : 0 < p) (hp' : p < 1)
    (hc : Comparison u a b p) : LocalWindow u p := by
  obtain ⟨e,z,r,h⟩ := hc
  intro s hs
  exact ⟨⟨fun i => middle (u i),upper_side ha hb hp' h (fun i => Classical.choose_spec (has_median (u i))) hs⟩,
    lower_side ha hb hp hp' h hs⟩
end Menu
#print axioms Menu.window

def MenuComparison : Prop :=
  ∀ u : ℕ → ℕ, Tendsto u atTop atTop → ∀ p ∈ Set.Ioo (1/3:ℝ) 1,
    Tendsto (phase ∘ u) atTop (𝓝 p) →
      Menu.Comparison u (cap ∘ u) (fun i => cap (u i)-1) p

theorem of_two (ha : AboveComparison) (hm : MenuComparison) : Conjecture10 := by
  apply of_phases
  intro u hu p hp ht
  rcases le_or_gt p (1/3) with h|h
  · have hh := peak_previous hu ht
    have hx : 1 ≤ 1+p := by linarith [hp.1]
    have hy : 1+p ≤ 4/3 := by linarith
    have hc := Root.of_above hh hx hy (ha.1 u hu p ⟨hp.1,h⟩ ht)
    exact Mixed.low_phase hu ht hp.1 h (Root.layer_fit u _) (Root.transfer hh hx hy (Root.layer_fit u _) hc)
  rcases hp.2.eq_or_lt with h'|h'
  · subst p
    have hh := High.peak hu ht
    exact Tilt.right hu ht (Root.endpoint hh (Root.single_of_above hh le_rfl (by norm_num) (ha.2 u hu ht)))
  exact Menu.window (High.peak hu ht) (peak_previous hu ht) (by linarith) h' (hm u hu p ⟨h,h'⟩ ht)
#print axioms of_two

end Response.Zigzag.Replica
end
