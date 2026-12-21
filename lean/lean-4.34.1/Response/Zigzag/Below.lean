module

public import Response.Zigzag.Refinement
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {u b m z : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ}

def rare (s : ∀ i, Finset (Graph (u i))) :=
  Tendsto (fun i => fraction (s i)) atTop (𝓝 0)

theorem rare.sub {s t : ∀ i, Finset (Graph (u i))} (h : rare t)
    (hs : ∀ᶠ i in atTop, s i ⊆ t i) : rare s := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [hs] with i hi
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hi)) (by positivity)

theorem rare.add {s t : ∀ i, Finset (Graph (u i))} (h : rare s) (h' : rare t) :
    rare (fun i => s i ∪ t i) := by
  unfold rare at *
  have hh := h.add h'
  rw [zero_add] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  exact Eventually.of_forall fun _ => union_bound (Subset.refl _)

theorem count_tail (h : Peak u b a) (hw : OrderAt u w v) (hv : a < v) :
    rare (u := u) fun i => univ.filter (fun G => w i < count (b i) G) := by
  have he := (h.amount.div hw).zero h.large (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [hw.pos] with i hi
  let S := univ.filter (fun G : Graph (u i) => w i < count (b i) G)
  have hc : (S.card:ℝ) * w i ≤ ∑ G : Graph (u i), (count (b i) G:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans (sum_le_sum (fun G hG => (mem_filter.mp hG).2.le))
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
  rw [fraction,div_le_div_iff₀ (by positivity) hi]
  rw [mean_count] at hc
  exact hc.trans_eq (by ring)

theorem shift (h : Peak u b a) : Peak u (fun i => b i+1) (a-1) := by
  refine ⟨h.large,?_,Root.next h⟩
  have hh := h.size.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (large_log.comp h.large))
  simpa only [Nat.cast_add,Nat.cast_one,add_div,Function.comp_def,add_zero] using hh

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
open Tilt Mixed
variable {u b m z : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ}

theorem enough (h : Peak u b a) (hw : OrderAt u w v) (hv : 0 < v) (hv' : v < 1) :
    ∀ᶠ i in atTop, 4*(w i+1)*(b i:ℝ)^2 ≤ u i ∧ 4 * log (u i) ≤ w i := by
  have hl : OrderAt u (fun i => log (u i)) 0 :=
    ⟨(large_log.comp h.large).eventually (eventually_gt_atTop 0),log_ratio.comp (large_log.comp h.large)⟩
  have h4 := OrderAt.fixed h.large (by norm_num : (0:ℝ)<4)
  have he := (h4.mul (hw.add (OrderAt.fixed h.large zero_lt_one) h.large)).mul
    (h.small.mul h.small)
  filter_upwards [he.smaller (OrderAt.base h.large) h.large (by rw [max_eq_left hv.le]; linarith),
    (h4.mul hl).smaller hw h.large (by linarith)] with i hi hj
  exact ⟨by rw [sq]; exact hi.le,hj.le⟩

theorem low_rare (h : Peak u b a) (hw : OrderAt u w v) (hv : 0 < v) (hv' : v < 1)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (z : ℕ → ℕ) :
    rare (u := u) fun i => univ.filter (lowChi (b i) (m i) (z i) (w i/2) (w i)) := by
  have he := ((OrderAt.fixed h.large zero_lt_one).div (OrderAt.base h.large)).zero h.large
    (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [mix_sizes h (smaller_cutoff h hm),eventual_steep h,hw.pos,enough h hw hv hv']
    with i hi hs ht hh
  have hn : (0:ℝ) < u i := by exact_mod_cast hi.1
  have hx := chromatic hi.1 hi.2.1 ht.le hh.1 hi.2.2.2 hs (w i/2) (z i)
  rw [fraction,div_le_iff₀ (by positivity)]
  refine hx.trans ?_
  rw [mul_comm (1/(u i:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr : w i/2 - w i ≤ -(log (u i) + log (u i)) := by linarith [hh.2]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr) hn.le) ?_
  rw [exp_neg,exp_add,exp_log hn]
  exact le_of_eq (by field_simp)

end Residue
namespace Residue
variable {u b m z : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ}

def excess (n b m : ℕ) (t : ℝ) :=
  univ.filter (fun G : Graph n => heavy b (lower b m t G) G)

theorem sparse (h : Peak u b a) (ha : a ≤ 1.07) (m : ℕ → ℕ) (w : ℕ → ℝ) :
    rare (u := u) fun i => excess (u i) (b i) (m i) (w i) := by
  refine rare.sub (Large.narrow h ha) ?_
  filter_upwards [h.small.pos] with i hi
  intro G hG
  obtain ⟨hu,P,hp,_,hh⟩ := mem_filter.mp hG
  let T := chosen (b i) P
  have he : ⌊(0.05:ℝ)*u i/b i⌋₊ ≤ T.card := by
    unfold Tilt.fits at hh
    have hh' : (u i:ℝ) < 20*T.card*(b i:ℝ) := by exact_mod_cast not_le.mp hh
    exact (Nat.floor_mono ((div_le_iff₀ hi).mpr
      (show (0.05:ℝ)*u i ≤ T.card*(b i:ℝ) by linarith))).trans (by simp)
  obtain ⟨U,_,hu',hc⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) he
  obtain ⟨hs,ha⟩ := hp.chosen_ok (b i)
  exact mem_filter.mpr ⟨hu,U,mem_mats.mpr ⟨hc,fun j hj k hk => ha j (hu' hj) k (hu' hk)⟩,
    hu'.trans hs⟩

end Residue
namespace Residue
variable {u b m z : ℕ → ℕ} {a v : ℝ} {w : ℕ → ℝ}

def irregular (n b m : ℕ) (t : ℝ) :=
  univ.filter (fun G : Graph n => ¬regular b m (lower b m t G) (t/2) G)

def below (n b m : ℕ) (t : ℝ) :=
  univ.filter (fun G : Graph n => (chi G:ℝ) ≤ Root.root b m G - 2*t)

theorem low_single (h : Peak u b a) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hw : OrderAt u w v) (hv : a-1 < v) (hv' : v < 1) :
    rare (u := u) fun i => below (u i) (b i) 0 (w i) \
      (irregular (u i) (b i) 0 (w i) ∪ excess (u i) (b i) 0 (w i)) := by
  have hm : ∀ᶠ i in atTop, (0:ℕ)^2 ≤ u i := Eventually.of_forall fun _ => by simp
  have he := low_rare (m := fun _ => 0) h hw (by linarith) hv' hm b
  have hr := Root.located (r := fun _ => 0) h ha ha' hm
  refine rare.sub ((he.add hr).add (count_tail (shift h) hw hv)) ?_
  refine Eventually.of_forall fun i G hG => ?_
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hG
  by_cases hg : Root.valid (b i) 0 G
  · by_cases hc : (count (b i+1) G:ℝ) ≤ w i
    · have hq : regular (b i) 0 (lower (b i) 0 (w i) G) (w i/2) G := by
        by_contra hh
        exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hg,hq,
        fun hh => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)),Or.inl rfl,hc,
        (mem_filter.mp hl).2⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_le.mp hc⟩)
  exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hg⟩))

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {u b m : ℕ → ℕ} {a v d : ℝ} {w : ℕ → ℝ}

theorem low_sparse (h : Peak u b a) (ha : 1 ≤ a) (ha' : a ≤ 1.07)
    (hw : OrderAt u w v) (hv : a-1 < v) (hv' : v < 1) :
    rare (u := u) fun i => below (u i) (b i) 0 (w i) \ irregular (u i) (b i) 0 (w i) := by
  refine rare.sub ((low_single h ha (by linarith) hw hv hv').add
    (sparse h ha' (fun _ => 0) w)) ?_
  refine Eventually.of_forall fun i G hG => ?_
  by_cases hh : G ∈ excess (u i) (b i) 0 (w i)
  · exact mem_union_right _ hh
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hG
  exact mem_union_left _ (mem_sdiff.mpr ⟨hl,fun hm => (mem_union.mp hm).elim hn hh⟩)

theorem low_transition (h : Peak u b a) (ha : 1 ≤ a) (ha' : a ≤ 4/3)
    (hw : OrderAt u w v) (hv : 0 < v) (hv' : v < 1)
    (hm : ∀ᶠ i in atTop, (m i)^2 ≤ u i) (hm' : OrderAt u (fun i => (m i:ℝ)) d)
    (hd : a-1 < d) :
    rare (u := u) fun i => below (u i) (b i) (m i) (w i) \
      (irregular (u i) (b i) (m i) (w i) ∪ excess (u i) (b i) (m i) (w i)) := by
  have he := low_rare h hw hv hv' hm (fun i => b i+1)
  have hr := Root.located h ha ha' hm
  have hf := count_tail (shift (shift h)) hw (by linarith)
  refine rare.sub (((he.add hr).add hf).add (count_tail (shift h) hm' hd)) ?_
  refine Eventually.of_forall fun i G hG => ?_
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hG
  by_cases hu : count (b i+1) G ≤ m i
  · apply mem_union_left
    by_cases hg : Root.valid (b i) (m i) G
    · by_cases hc : (count (b i+1+1) G:ℝ) ≤ w i
      · have hq : regular (b i) (m i) (lower (b i) (m i) (w i) G) (w i/2) G := by
          by_contra hh
          exact hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
        exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hg,hq,
          fun hh => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩)),Or.inr ⟨rfl,hu⟩,hc,
          (mem_filter.mp hl).2⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_le.mp hc⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hg⟩))
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,Nat.cast_lt.mpr (not_le.mp hu)⟩)

end Residue
#print axioms Residue.low_sparse
#print axioms Residue.low_single
#print axioms Residue.low_transition

end Response.Zigzag.Replica
end
