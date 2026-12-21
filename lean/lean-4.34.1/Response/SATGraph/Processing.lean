module

public import Response.SATGraph.Transfer
@[expose] public section

/-!
# Forgetting labels and randomized decoding

All costs here are costs of observations. A single stochastic map may be
used for completion, relabelling or a subsequent simulation. The reference
need not have full support, and a zero atom never generates a log error.
-/

open scoped Classical
open Response.ER Response.ER.Probe Finset Real
noncomputable section
namespace Response.SATGraph

variable {X Y : Type} [Fintype X] [Fintype Y]

def mix (q : Probe.Law X) (K : X → Probe.Law Y) : Probe.Law Y where
  w y := avg q (fun x => (K x).w y)
  nonneg _ := Probe.nonneg q fun x => (K x).nonneg _
  total := by
    unfold avg
    rw [sum_comm]
    simp only [← mul_sum,Probe.Law.total,mul_one]

theorem avg_mix (q : Probe.Law X) (K : X → Probe.Law Y) (f : Y → ℝ) :
    avg (mix q K) f = avg q (fun x => avg (K x) f) := by
  simp only [mix,avg,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def atom (x : X) : Probe.Law X where
  w y := if x = y then 1 else 0
  nonneg _ := by split <;> simp
  total := by simp

@[simp] theorem avg_atom (x : X) (f : X → ℝ) : avg (atom x) f = f x := by
  simp [avg,atom]

def push (q : Probe.Law X) (f : X → Y) := mix q (fun x => atom (f x))

@[simp] theorem avg_push (q : Probe.Law X) (f : X → Y) (g : Y → ℝ) :
    avg (push q f) g = avg q (fun x => g (f x)) := by
  simp [push,avg_mix]

theorem law_ext {q p : Probe.Law X} (h : ∀ f, avg q f = avg p f) : q = p := by
  have he : q.w = p.w := by
    funext x
    simpa [avg] using h (fun y => if y = x then 1 else 0)
  cases p
  cases q
  simp_all

def Dominated (q p : Probe.Law X) := ∀ x, 0 < q.w x → 0 < p.w x

def likelihood (q p : Probe.Law X) (x : X) := q.w x / p.w x

def divergence (q p : Probe.Law X) := avg q fun x => log (likelihood q p x)

theorem avg_change {q p : Probe.Law X} (h : Dominated q p) (f : X → ℝ) :
    avg p (fun x => likelihood q p x * f x) = avg q f := by
  apply sum_congr rfl
  intro x _
  unfold likelihood
  rcases (q.nonneg x).eq_or_lt with hz | hp
  · simp [← hz]
  rw [← mul_assoc, mul_div_cancel₀ _ (h x hp).ne']

theorem mix_pos {q : Probe.Law X} {K : X → Probe.Law Y} {x : X} {y : Y}
    (hx : 0 < q.w x) (hy : 0 < (K x).w y) : 0 < (mix q K).w y := by
  exact (mul_pos hx hy).trans_le
    (single_le_sum (f := fun z => q.w z * (K z).w y)
      (fun z _ => mul_nonneg (q.nonneg _) ((K z).nonneg _)) (mem_univ x))

theorem Dominated.mix {q p : Probe.Law X} (h : Dominated q p) (K : X → Probe.Law Y) :
    Dominated (mix q K) (mix p K) := by
  intro y hy
  have ex : ∃ x, 0 < q.w x * (K x).w y := by
    by_contra! hn
    exact hy.not_ge (sum_nonpos fun x _ => hn x)
  obtain ⟨x,hx⟩ := ex
  exact mix_pos (h x (pos_of_mul_pos_left hx ((K x).nonneg y)))
    (pos_of_mul_pos_right hx (q.nonneg x))

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 0 < x → 0 < y) : x * log y + x ≤ x * log x + y := by
  rcases hx.eq_or_lt with h₀|hx
  · simpa [← h₀]
  have h' := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h hx) hx)) hx.le
  rw [log_div (h hx).ne' hx.ne', mul_sub x (_/_), mul_div_cancel₀ _ hx.ne'] at h'
  linarith

theorem data_processing {q p : Probe.Law X} (h : Dominated q p) (K : X → Probe.Law Y) :
    divergence (mix q K) (mix p K) ≤ divergence q p := by
  let r := likelihood q p
  let t := likelihood (mix q K) (mix p K)
  have bound (x : X) : r x * avg (K x) (fun y => log (t y)) + r x ≤
      r x * log (r x) + avg (K x) t := by
    rw [← Probe.scale]
    have b (y : Y) : (K x).w y * (r x * log (t y) + r x) ≤
        (K x).w y * (r x * log (r x) + t y) := by
      rcases ((K x).nonneg y).eq_or_lt with h₀|hy
      · simp [← h₀]
      apply mul_le_mul_of_nonneg_left _ hy.le
      apply tangent (div_nonneg (q.nonneg _) (p.nonneg _))
        (div_nonneg ((mix q K).nonneg _) ((mix p K).nonneg _))
      intro hr
      have hq : 0 < q.w x := (div_pos_iff_of_pos_right
        (show 0 < p.w x by
          rcases (p.nonneg x).eq_or_lt with hz | hp
          · simp [← hz] at hr
          · exact hp)).mp hr
      exact div_pos (mix_pos hq hy) (mix_pos (h _ hq) hy)
    have c : avg (K x) (fun y => r x * log (t y) + r x) ≤
        avg (K x) (fun y => r x * log (r x) + t y) := sum_le_sum fun y _ => b y
    simpa only [Probe.add,avg_const] using c
  have hc := Probe.mono p bound
  have norm {A : Type} [Fintype A] {q p : Probe.Law A} (hh : Dominated q p) :
      avg p (likelihood q p) = 1 := by
    simpa using avg_change hh (fun _ => 1)
  unfold r t at hc
  rw [Probe.add,Probe.add,avg_change h,avg_change h,norm h,
    ← avg_mix,← avg_mix,norm (h.mix K)] at hc
  exact le_of_add_le_add_right hc

theorem dominated_uniform [Nonempty X] (q : Probe.Law X) : Dominated q (uniform X) := by
  intro _ _
  simp only [uniform]
  positivity

theorem divergence_uniform [Nonempty X] (q : Probe.Law X) :
    divergence q (uniform X) = flatCost q := by
  have hc : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hv : divergence q (uniform X) = avg q (fun x => log (q.w x) + log (Fintype.card X)) := by
    apply sum_congr rfl
    intro x _
    rcases (q.nonneg x).eq_or_lt with hz|hp
    · simp [← hz]
    simp [likelihood, uniform, log_mul hp.ne' hc.ne']
  rw [hv,Probe.add,avg_const,flatCost,Profile.entropy,sub_neg_eq_add,add_comm]
  rfl

theorem flat_processing [Nonempty X] [Nonempty Y] (q : Probe.Law X)
    (K : X → Probe.Law Y) (h : mix (uniform X) K = uniform Y) :
    flatCost (mix q K) ≤ flatCost q := by
  have b := data_processing (dominated_uniform q) K
  rwa [h,divergence_uniform,divergence_uniform] at b

end Response.SATGraph
