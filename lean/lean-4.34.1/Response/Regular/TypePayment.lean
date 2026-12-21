module

public import Response.Regular.BalancedWords
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {X V : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]

def typeSet (V : Type) [Fintype V] [DecidableEq V] (t : X → ℕ) :=
  univ.filter fun y : V → X => histogram y = t

theorem type_payment {p l : Probe.Law X} {t : X → ℕ} {η : ℝ}
    (typ : Typical V l t) (cap : ∀ x, l.w x ≤ exp η * p.w x) :
    1 ≤ ((Fintype.card V:ℝ)+1)^Fintype.card X *
      (exp (Fintype.card V*η) * ∑ y ∈ typeSet V t, ∏ i, p.w (y i)) := by
  refine (mode l t typ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : Profile.mass V l t = ∑ y ∈ typeSet V t, ∏ i, l.w (y i) := by
    simp [Profile.mass,Probe.avg,Probe.iid,typeSet,sum_filter]
  rw [e,mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h := prod_le_prod₀ (s:=univ) (fun i _ => l.nonneg (y i)) (fun i _ => cap (y i))
  rwa [prod_mul_distrib,prod_const,card_univ,← exp_natCast_mul] at h

theorem type_support {p l : Probe.Law X} {t : X → ℕ} {η : ℝ}
    (typ : Typical V l t) (cap : ∀ x, l.w x ≤ exp η * p.w x)
    {y : V → X} (hy : y ∈ typeSet V t) (v : V) : 0 < p.w (y v) := by
  have g : 0 < histogram y (y v) := Fintype.card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
  have z : 0 < (histogram y (y v):ℝ) := by exact_mod_cast g
  rw [(mem_filter.mp hy).2,typ] at z
  exact pos_of_mul_pos_right
    ((pos_of_mul_pos_right z (Nat.cast_nonneg _)).trans_le (cap _)) (exp_pos _).le

end Response.Regular
