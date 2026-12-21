module

public import ERGridContraction
@[expose] public section

/-! The low-information estimate controls the full squared distance,
including the wildcard coordinate. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

def lowTest (k : ℕ) : C(T k,ℝ) where
  toFun t := (∑ a, (t.2.val a - (1 - t.1.val)/(k:ℝ))^2) +
    ((1-∑ a,t.2.val a) - (1-∑ _a : Fin k,(1-t.1.val)/(k:ℝ)))^2
  continuous_toFun := by
    have hc : Continuous (fun t : T k => (1-t.1.val)/(k:ℝ)) := by fun_prop
    exact (continuous_finsetSum _ fun a _ => ((Mask.hard_cont a).sub hc).pow 2).add
      (((continuous_const.sub (continuous_finsetSum _ fun a _ => Mask.hard_cont a)).sub
        (continuous_const.sub (continuous_finsetSum _ fun _ _ => hc))).pow 2)

theorem low_nn (t : T k) : 0 ≤ lowTest k t :=
  add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem none_eq (p : List (Channel.Letter k)) (h : Channel.Z p ≠ 0) :
    normalizedLetter p none = 1 - ∑ a, normalizedLetter p (some a) := by
  have e : ∑ a, normalizedLetter p a = 1 := by
    unfold normalizedLetter
    rw [← sum_div, raw_letter_sum, div_self h]
  rw [Fintype.sum_option] at e
  exact eq_sub_of_add_eq e

theorem paid_low (y : Fin n → T k) :
    paid hk n (lowTest k) y =
      tiltedSquare (oldWord (col k).letter y) (oldWord (symmetricFamily hk (u k)).letter y) := by
  change ratio hk y * lowTest k (out hk n y) = ratio hk y * _
  by_cases h : Channel.Z (oldWord (col k).letter y) = 0
  · rw [ratio_eq,h,zero_div,zero_mul,zero_mul]
  apply congrArg (ratio hk y * ·)
  rw [Fintype.sum_option, none_eq _ h, none_eq (oldWord (symmetricFamily hk (u k)).letter y) (continuous_family_prior_positive hk (u k) y).ne']
  simp_rw [prior_out hk]
  rw [add_comm]
  rfl

theorem Grid.low_step (G : Grid k)
    (hL : 10000 ≤ Real.log k) (hw : avg G.u G.bare ≤ 1/((k:ℝ)-1))
    (lo : 1.9999*(k:ℝ)*Real.log k ≤ d) (hi : d ≤ 2.0001*(k:ℝ)*Real.log k)
    (mom : ∀ a, moment G.law a < 0.0001) :
    updateRead hk d (lowTest k) G.law ≤
      Real.exp (-0.8*Real.log k) * (∫ t, lowTest k t ∂G.law.toMeasure) := by
  have s (a : Fin k) :
      avg (mixedLaw G.u G.v) (fun x => ((G.post x).p a)^2) ≤ 0.0001/(k:ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0:ℝ) < k)).mpr
    rw [mul_comm,avg_mixed]
    have m := mom a
    rw [G.mom,G.avg_pair] at m
    exact m.le
  have eq : updateRead hk d (lowTest k) G.law = lowPoissonOutput d G.u G.v G.post (G.pre hk) := by
    unfold updateRead lowPoissonOutput
    refine tsum_congr fun n => congrArg (poissonMass d n * ·) ?_
    rw [G.iid_read]
    simp_rw [paid_low hk,G.word_eq hk]
    rfl
  rw [eq,G.read,G.avg_pair]
  exact (low_cavity_contraction d G.u G.v (G.pre hk) G.post G.bare (G.mean hk)
    (fun i => (G.base i).property) (fun _ _ => rfl) hk hL hw lo hi s).trans
    (mul_le_mul_of_nonneg_left (hard_le_full G.u G.v (G.pre hk) G.post) (Real.exp_pos _).le)

theorem low_flat {P : ER.Law} {μ : ProbabilityMeasure (T k)}
    (hd : 0 < d) (hL : 10000 ≤ Real.log k)
    (lo : 1.9999*(k:ℝ)*Real.log k ≤ d) (hi : d ≤ 2.0001*(k:ℝ)*Real.log k)
    (hw : wild P ≤ 1/((k:ℝ)-1)) (h : Balanced P μ) (hp : Push hk d μ μ) (low : Low μ) :
    ∀ᵐ t ∂μ.toMeasure, ∀ a, t.2.val a = (1-t.1.val)/(k:ℝ) := by
  have good (a : Fin k) : moment μ a ∈ Set.Iio (0.0001:ℝ) := by
    have hsmall : (0.000001:ℝ) < 0.0001 := by norm_num
    exact (low a).trans_lt hsmall
  have hc : Real.exp (-0.8*Real.log k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  filter_upwards [contraction hk hd hw h hp isOpen_Iio good (lowTest k) low_nn hc
    (fun G gw => G.low_step hk hL gw lo hi)] with t ht
  intro a
  have h₁ : (t.2.val a - (1-t.1.val)/k)^2 ≤ lowTest k t :=
    (single_le_sum (f:=fun b => (t.2.val b - (1-t.1.val)/k)^2)
      (fun b _ => sq_nonneg _) (mem_univ a)).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [ht] at h₁
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₁ (sq_nonneg _)))

#print axioms low_flat
end Response.ERLower.Chart
