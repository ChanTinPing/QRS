module

public import Response.ER.Clash
@[expose] public section
open Finset Real Equiv Response.Regular
noncomputable section
namespace Response.ER.Profile
open Probe
variable {V D A : Type} [Fintype V] [Fintype D] [Fintype A]
    [DecidableEq V] [DecidableEq D] [DecidableEq A]

def Joint (g : V → D) (a : V → A) (q : D → Probe.Law A) :=
  ∀ i j, (histogram (fun v => (g v,a v)) (i,j):ℝ) = histogram g i * (q i).w j

def lines (g : V → D) (q : D → Probe.Law A) :=
  ∑ i, (histogram g i:ℝ) * entropy (q i)

omit [DecidableEq V] in
theorem by_groups (g : V → D) (f : D → ℝ) :
    ∑ v, f (g v) = ∑ i, (histogram g i:ℝ) * f i := by
  simp only [hist_sum,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul,ite_mul,
      one_mul,zero_mul]
  rw [sum_comm (f := fun i v => if g v = i then f i else 0)]
  simp

omit [DecidableEq V] in
theorem Joint.likelihood {g : V → D} {a : V → A} {q : D → Probe.Law A}
    (h : Joint g a q) : ∏ v, (q (g v)).w (a v) = exp (-(lines g q)) := by
  have hp (v : V) : 0 < (q (g v)).w (a v) := by
    have hh : 0 < (histogram (fun x => (g x,a x)) (g v,a v):ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩)
    rw [h _ _] at hh
    exact pos_of_mul_pos_right hh (by positivity)
  rw [← Real.exp_log (prod_pos (fun i _ => hp i)),Real.log_prod (fun i _ => (hp i).ne')]
  congr 1
  have he := by_groups (fun v => (g v,a v)) (fun z => log ((q z.1).w z.2))
  rw [Fintype.sum_prod_type] at he
  refine he.trans ?_
  unfold Joint at h
  simp only [h,lines,entropy,mul_neg, sum_neg_distrib,neg_neg,mul_sum,mul_assoc]

theorem joint_count (g : V → D) (q : D → Probe.Law A) (s : Finset (V → A))
    (hs : ∀ a ∈ s, Joint g a q) :
    (s.card:ℝ) ≤ exp (lines g q) := by
  have he : ∑ a : V → A, ∏ v, (q (g v)).w (a v) = 1 := by
    rw [← Fintype.prod_sum (fun v => (q (g v)).w)]
    simp [Probe.Law.total]
  have hu : ∑ a ∈ s, ∏ v, (q (g v)).w (a v) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ =>
      prod_nonneg (fun v _ => (q (g v)).nonneg (a v)))).trans_eq he
  rw [sum_congr rfl (fun a ha => (hs a ha).likelihood),sum_const,nsmul_eq_mul,exp_neg,
    ← div_eq_mul_inv] at hu
  exact (div_le_one (exp_pos _)).mp hu
end Response.ER.Profile
