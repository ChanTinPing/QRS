module

public import ZigzagProfileFamily
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Residue
variable {u B : ℕ → ℕ} {a : ℝ}

def tooMany {n : ℕ} (b : ℕ) (G : Graph n) :=
  0.0002*n < ((count b G:ℝ)+count (b+1) G) * exp (-0.14*b)

theorem typical (h : Peak u B a) (ha : a ≤ 4/3) :
    rare (u:=u) (fun i => univ.filter (tooMany (B i))) := by
  have hr : OrderAt u (fun i => exp (0.14*B i)) (0.14*(2/log 2)) := by
    refine ⟨Eventually.of_forall (fun _ => exp_pos _),?_⟩
    simpa only [log_exp,mul_div_assoc] using h.size.const_mul 0.14
  have hw := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<0.0001)).mul
    (OrderAt.base h.large)).mul hr
  have hx : a < 0+1+0.14*(2/log 2) := by
    have he : 2.8 < 2 / log 2 := (lt_div_iff₀ base_pos).mpr (by linarith [log_two_lt_d9])
    linarith
  refine rare.sub ((count_tail h hw hx).add (count_tail (Residue.shift h) hw (by linarith))) ?_
  refine Eventually.of_forall ?_
  intro i G hg
  by_contra hf
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hf
  have he := (mem_filter.mp hg).2
  unfold tooMany at he
  rw [neg_mul,exp_neg,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _)] at he
  linarith only [he,hf.1,hf.2]

#print axioms typical
end Response.Zigzag.Replica.Profile
