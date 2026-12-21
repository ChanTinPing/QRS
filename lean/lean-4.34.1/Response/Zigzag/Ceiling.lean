module

public import Response.Zigzag.Opt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Response.Zigzag.OffDiagonal
public import Response.Zigzag.Coef
public import Response.Zigzag.Gain
public import Response.Zigzag.Curve
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Tilt
variable {b n q : ℕ} {y K : ℝ}

theorem top_term (hb : 50 ≤ b) (hg : 2 ≤ gap b y) : p b y b ≤ b := by
  have h2 : 2 ≤ b := by omega
  have h1 : 1 ≤ b := by omega
  have ht := Tilt.total h2 y
  have hu : 1 ≤ (b:ℝ) * ∑ i ∈ Ico 1 (b-1), p b y i := by
    have hh : gap b y ≤ (∑ i ∈ Ico 1 b, p b y i) + b * ∑ i ∈ Ico 1 (b-1), p b y i := by
      unfold gap
      rw [← sum_Ico_consecutive _ (by omega : 1 ≤ b-1) (by omega : b-1 ≤ b),
        ← sum_Ico_consecutive (p b y) (by omega : 1 ≤ b-1) (by omega : b-1 ≤ b),
        show Ico (b-1) b = {b-1} by ext i; simp; omega, sum_singleton, sum_singleton,
        Nat.cast_sub h1, Nat.cast_one,sub_sub_cancel,one_mul,add_right_comm, mul_sum, ← sum_add_distrib]
      apply add_le_add_left
      apply sum_le_sum
      intro i _
      have := p_pos h2 y i
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    linarith
  have hd : ∑ i ∈ Ico 1 (b-1), p b y (i+1) ≤ 1 := by
    rw [← ht]
    have he := sum_Ico_add (p b y) 1 (b-1) 1
    rw [Nat.sub_add_cancel h1] at he
    simp_rw [Nat.add_comm 1] at he
    rw [he]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hi => by simp at hi ⊢;omega) (fun i _ _ => (p_pos h2 y i).le)
  let C := (b:ℝ) * 2^(b-1)
  have hc : 0 < C := by unfold C; positivity
  have he : (∑ i ∈ Ico 1 (b-1), p b y i) * exp y ≤ C := by
    apply le_trans _ (mul_le_of_le_one_left hc.le hd)
    rw [sum_mul,sum_mul]
    apply sum_le_sum
    intro i hi
    rw [← Tilt.ratio]
    apply mul_le_mul_of_nonneg_left _ (p_pos h2 y _).le
    have := (mem_Ico.mp hi).2
    exact mul_le_mul (by exact_mod_cast (show i+1 ≤ b by omega))
      (pow_le_pow_right₀ (by norm_num) this.le) (by positivity) (by positivity)
  have hh := Tilt.ratio b (b-1) y
  rw [Nat.sub_add_cancel h1,Nat.cast_sub h1,Nat.cast_one,sub_add_cancel] at hh
  have hm : p b y (b-1) ≤ 1 := by
    rw [← ht]
    exact single_le_sum (fun i _ => (p_pos h2 y i).le) (mem_Ico.mpr ⟨by omega,by omega⟩)
  apply le_of_mul_le_mul_right _ hc
  change p b y b * ((b:ℝ)*2^(b-1)) ≤ _
  rw [hh]
  apply (mul_le_of_le_one_left (exp_pos y).le hm).trans
  apply (le_mul_of_one_le_left (exp_pos y).le hu).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Tilt
variable {b n q : ℕ} {y K : ℝ}

def ceiling (n b : ℕ) := (n:ℝ) * b * (d b / (n:ℝ)^b) * (20/19)^b

theorem upper_log {x j z : ℝ} (hb : 2 ≤ b) (hx : (b:ℝ) < x) (hj : 1 < j)
    (hc : critical b (x-b) (j-1) z) (y : ℝ) :
    logWeight b (x-b) (j-1) z - logWeight b x j y ≤
      log j + b*y - log (Tilt.Z b y) - b*log (x-b) := by
  have h1 := tangent (show 0 < x by linarith [(Nat.cast_nonneg (α := ℝ) b)]) (sub_pos.mpr hx)
  have h2 := tangent (sub_pos.mpr hj) (show 0 < j by linarith)
  have h3 := tilt_min hb (by linarith) hc y
  unfold logWeight free at *
  linarith

theorem upper_exp {x j z : ℝ} (hb : 50 ≤ b) (hx : (b:ℝ) < x) (hx' : (19/20:ℝ)*n ≤ x-b)
    (hj : 1 < j) (hj' : j ≤ n)
    (hc : critical b (x-b) (j-1) z) (hy : 2 ≤ gap b y) :
    exp (logWeight b (x-b) (j-1) z) ≤ ceiling n b * exp (logWeight b x j y) := by
  have hn : 0 < (n:ℝ) := by linarith
  have h2 : 2 ≤ b := by omega
  have h1 := exp_le_exp.mpr (upper_log h2 hx hj hc y)
  rw [exp_sub,exp_sub,exp_sub,exp_add,exp_log (by linarith : 0 < j),
    exp_log (z_pos h2 y),exp_natCast_mul _ (log (x-b)), exp_log (sub_pos.mpr hx)] at h1
  rw [← div_le_iff₀ (exp_pos _)]
  apply h1.trans
  have ht : j*p b y b*(d b/(x-b)^b) = j*exp (b*y)/Tilt.Z b y/(x-b)^b := by
    have := d_pos b
    unfold p monomial
    field_simp
  rw [← ht]
  apply le_trans (mul_le_mul (mul_le_mul hj' (top_term hb hy) (p_pos h2 y b).le hn.le)
    (div_le_div_of_nonneg_left (d_pos b).le (pow_pos (by positivity : 0 < (19/20:ℝ)*n) _)
      (pow_le_pow_left₀ (by positivity) hx' b)) (by have := d_pos b;have := sub_pos.mpr hx;positivity)
    (by positivity))
  unfold ceiling
  rw [mul_pow,show (20/19:ℝ) = (19/20:ℝ)⁻¹ by norm_num,inv_pow]
  exact le_of_eq (by field_simp)


end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Tilt
variable {b n q : ℕ} {K : ℝ}

theorem upper (h : Bracket n b K) (hf : fits n b (q+1)) :
    termWeight n b K (q+1) ≤ ceiling n b * termWeight n b K q := by
  have hj : J K (q+1) = J K q - 1 := by unfold J; push_cast; ring
  have hx : X n b (q+1) = X n b q - b := by unfold X; push_cast; ring
  obtain ⟨hp,_,h1,_,_⟩ := h.room (budget hf)
  have hu := (lt_div_iff₀ hp).mp h1
  rw [hj] at hp
  rw [hx,hj] at hu
  have hb : (50:ℝ) ≤ b := by exact_mod_cast h.size
  have hk := h.high
  have hl := h.low
  have hm := h.pos
  have hg : 2 ≤ gap b (yStar b (X n b q) (J K q)) := by
    rw [gap_eq (by have := h.size;omega) (stationary h (budget (fits_before hf))),le_sub_comm,
      div_le_iff₀ (by linarith : 0 < J K q)]
    unfold X J
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hs := stationary h (budget hf)
  unfold termWeight
  generalize yStar b (X n b (q+1)) (J K (q+1)) = z at hs ⊢
  rw [hx,hj] at hs ⊢
  apply upper_exp h.size (by linarith) _ (by linarith) _ hs hg
  · have hh : 20 * (q+1:ℝ) * b ≤ n := by exact_mod_cast hf
    unfold X
    linarith
  unfold J
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

def raw (n b : ℕ) (K : ℝ) (s : ℕ) := if fits n b s then termWeight n b K s else 0

theorem raw_nn (n b : ℕ) (K : ℝ) (s : ℕ) : 0 ≤ raw n b K s := by
  unfold raw; split
  · exact (exp_pos _).le
  exact le_rfl

theorem raw_pos (n b : ℕ) (K : ℝ) : 0 < raw n b K 0 := by
  rw [raw,ite_eq_left (by simp [fits])]
  exact exp_pos _

theorem raw_bound (h : Bracket n b K) (s : ℕ) : raw n b K (s+1) ≤ ceiling n b * raw n b K s := by
  by_cases h' : fits n b (s+1)
  · rw [raw,ite_eq_left h',raw,ite_eq_left (fits_before h')]
    exact upper h h'
  rw [raw,ite_eq_right h']
  exact mul_nonneg (by unfold ceiling; have := d_pos b; positivity) (raw_nn _ _ _ _)

theorem raw_support (h : Bracket n b K) (s : ℕ) (hh : raw n b K s ≠ 0) : s ≤ n := by
  have he : fits n b s := by by_contra hn;exact hh (ite_eq_right hn)
  have := h.size
  unfold fits at he
  nlinarith

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Tilt
variable {u b : ℕ → ℕ} {a : ℝ} (h : Peak u b a)

def tax := 2/log 2 * log (20/19)

theorem tax_small : 2*tax < 1/3 := by
  have hh : 2/log 2 ≤ 3 := by rw [div_le_iff₀ base_pos];linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul hh (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20/19))
    (log_nonneg (by norm_num)) (by norm_num)
  unfold tax
  linarith

include h
theorem ceiling_rate : OrderAt u (fun i => ceiling (u i) (b i)) (1-a+tax) := by
  have ht : OrderAt u (fun i => (20/19:ℝ)^(b i)) tax := by
    refine ⟨Eventually.of_forall fun _ => by positivity,?_⟩
    apply (h.size.mul_const (log (20/19))).congr
    intro i
    rw [log_pow,div_mul_eq_mul_div]
  have hh := (((OrderAt.base h.large).mul h.small).mul ((falling h).div h.amount)).mul ht
  rw [show (1:ℝ)+0+(0-a)+tax = 1-a+tax by ring] at hh
  apply hh.cong
  filter_upwards [h.amount.pos] with i hi
  rw [ceiling,← d_id]
  congr 2
  field_simp

theorem error_rate (ha : 1 ≤ a) : OrderAt u
    (fun i => total (u i) (b i) * (ceiling (u i) (b i))^2) (2*tax) := by
  have hh := (total_rate h ha).mul ((ceiling_rate h).nat 2)
  rw [show 2*a-2+(2:ℕ)*(1-a+tax) = 2*tax by push_cast;ring] at hh
  exact hh

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

open Tilt
variable {n b : ℕ} {K : ℝ}

theorem ceiling_nn (n b : ℕ) : 0 ≤ ceiling n b := by
  unfold ceiling;have := d_pos b;positivity

theorem addition (h : Bracket n b K) (i : Label n b) (A : Finset (Label n b)) (hi : i ∉ A) :
    Palm.inc (value (weight K)) i A ≤ ceiling n b := by
  let _ : DecidableEq (Label n b) := fun _ _ => Classical.propDecidable _
  have hp := pack n b K
  have hu : (∑ T ∈ A.powerset, weight K (insert i T)) ≤ ceiling n b * partition (weight K) A := by
    rw [as_sum,mul_sum]
    apply sum_le_sum
    intro T hT
    by_cases hw : weight K (insert i T) = 0
    · rw [hw]
      exact mul_nonneg (ceiling_nn n b) (valid _ _)
    obtain ⟨ha,hf⟩ := feasible hw
    have hh := ha.sub (subset_insert i T)
    have ht := card_insert_of_notMem (show i ∉ T from fun he => hi (mem_powerset.mp hT he))
    rw [weight,ite_eq_left ⟨ha,hf⟩,ht]
    rw [ht] at hf
    rw [weight,ite_eq_left ⟨hh,fits_before hf⟩]
    exact upper h hf
  have hh := add_one_le_exp (Palm.inc (value (weight K)) i A)
  rw [Palm.inc,hp.ratio,le_div_iff₀ (hp.positive _),add_term _ hi] at hh
  unfold Palm.inc
  apply le_of_mul_le_mul_right _ (hp.positive A)
  linarith

theorem graph_compare (h : Bracket n b K) {ψ g : ℝ → ℝ} {M L : ℝ}
    (hd : ∀ D : ℝ, 0 ≤ D → (cand n b).price univ (fun _ _ => D) ≤
      Fintype.card (Graph n) * total n b * D / 2)
    (hψ : ∀ x, HasDerivAt ψ (g x) x) (hk : ∀ x, |g x| ≤ M)
    (hl : ∀ x y, |g x - g y| ≤ L * |x-y|) (hl' : 0 ≤ L) :
    |(cand n b).actual univ (ψ ∘ value (weight K)) -
      Fintype.card (Graph n) * (cand n b).iid univ (ψ ∘ value (weight K))| ≤
      Fintype.card (Graph n) * (total n b * (ceiling n b)^2) * (M+L) / 2 := by
  have hm := (abs_nonneg _).trans (hk 0)
  have := ceiling_nn n b
  apply ((pack n b K).compare univ (fun _ => ceiling n b)
    (fun i _ => addition h i) hψ hk hl hl').trans
  exact (hd _ (by positivity)).trans_eq (by ring)

end Response.Zigzag.Replica
end
