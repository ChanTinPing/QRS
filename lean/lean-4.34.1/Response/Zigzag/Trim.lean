module

public import Response.Zigzag.MixedSlope
public import Response.Zigzag.Invert
@[expose] public section
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Tilt
variable {n b m : ℕ} {K : ℝ}

def trim (n b : ℕ) (a : ℝ) := min ((n:ℝ)/(b-4)) (project n b a)

theorem trim_ok (hn : 0 < n) (hb : 50 ≤ b) (a : ℝ) : narrow n b (trim n b a) := by
  have hh := bracket hn hb a
  have h : (50:ℝ) ≤ b := by exact_mod_cast hb
  have h4 : 0 < (b:ℝ)-4 := by linarith
  have h2 : 0 < (b:ℝ)-2 := by linarith
  have hp : 0 < trim n b a := lt_min (by positivity) hh.pos
  have hl : (b-4:ℝ) * trim n b a ≤ n := by
    rw [mul_comm]; exact (le_div_iff₀ h4).mp (min_le_left _ _)
  refine ⟨⟨hb,hp,by linarith,?_⟩,hl⟩
  rw [mul_comm]
  exact (div_le_iff₀ h2).mp (le_min (div_le_div_of_nonneg_left (by positivity) h4
    (by linarith)) ((div_le_iff₀ h2).mpr (by rw [mul_comm]; exact hh.high)))

theorem trim_dist (h : narrow n b K) (a : ℝ) : |trim n b a-K| ≤ |a-K| := by
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.1.size
  have hl : K ≤ (n:ℝ)/(b-4) := (le_div_iff₀ (by linarith : 0 < (b:ℝ)-4)).mpr
    (by rw [mul_comm]; exact h.2)
  apply le_trans _ (closer h.1 a)
  unfold trim
  rcases le_total (project n b a) ((n:ℝ)/(b-4)) with he|he
  · rw [min_eq_right he]
  rw [min_eq_left he,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr (hl.trans he))]
  exact sub_le_sub he le_rfl

def meeting (b m : ℕ) (r : ℝ) (G : Graph n) : Prop :=
  ∃ K, narrow n b K ∧ |mixed b m K G| ≤ r ∧ |(chi G:ℝ)-K| ≤ r

def outside (n b m : ℕ) (r : ℝ) :=
  univ.filter (fun G : Graph n => ¬meeting b m r G)

def MixedComparison (u b m : ℕ → ℕ) (p : ℝ) : Prop :=
  ∃ v : ℝ, v < 1-p/2 ∧ Tendsto (fun i => fraction
    (outside (u i) (b i) (m i) ((u i:ℝ)^v))) atTop (𝓝 0)

theorem invert_mix (hn : 0 < n) (hb : 50 ≤ b) (hu : 8*b ≤ n) (hm : 20*m*(b+1) ≤ n) (a w r : ℝ) :
    prob n (fun x => x ∈ Set.Icc a (a+w)) ≤
      fraction (hits (mixed (n := n) b m (trim n b a)) univ (-(radius n b r w)) (2*radius n b r w)) +
        fraction (outside n b m r) := by
  have hp (p : ℝ → Prop) :
      prob n p = fraction (univ.filter fun G : Graph n => p (chi G : ℝ)) := rfl
  rw [hp]
  have hfilt (p : Graph n → Prop) {G : Graph n} (hG : G ∈ univ.filter p) : p G :=
    (mem_filter.mp hG).2
  apply union_bound
  intro G hG
  by_cases he : meeting b m r G
  · obtain ⟨K,hk,hf,hc⟩ := he
    obtain ⟨hl,hr⟩ := hfilt (fun H => (chi H : ℝ) ∈ Set.Icc a (a+w)) hG
    have hd : |trim n b a-K| ≤ w+r := by
      apply (trim_dist hk a).trans
      rw [abs_le] at hc ⊢
      constructor <;> linarith
    have hx := (mixed_lipschitz (trim_ok hn hb a) hk hu hm G).trans
      (mul_le_mul_of_nonneg_right hd (slope_nn _ _))
    rw [abs_le] at hf hx
    refine mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,?_,?_⟩))
    all_goals unfold radius; linarith
  exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,he⟩))
end Response.Zigzag.Tilt
