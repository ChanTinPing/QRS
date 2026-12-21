module

public import ZigzagPosMomSwitch
@[expose] public section

/-! Bound the Laplace transform of the local pair and top counts by
a differential inequality under the finite exponentially tilted law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

variable {X : Type} [DecidableEq X] {V C : Finset X}

def LocalVariation (V : Finset X) (b : ℕ) (F : Equiv.Perm V → ℝ) (δ : ℝ) :=
  ∀ (σ τ : Equiv.Perm V) (D : Finset X), D.card ≤ 2*b →
    (∀ v ∈ V, v ∉ D → Slots.move τ v = v) → F (σ*τ) ≤ F σ + δ

theorem local_exp_control {b : ℕ} {F : Equiv.Perm V → ℝ} {δ t : ℝ}
    (var : LocalVariation V b F δ) (dn : 0 ≤ δ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    LocalControl V b (fun σ => exp (-t*F σ)) (exp (-δ)) := by
  intro σ τ D small fixed
  rw [← exp_add]
  apply exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (var σ τ D small fixed) ht.1,
    mul_le_mul_of_nonneg_right ht.2 dn]

theorem local_laplace {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (μ L : ℝ)
    (slope : ∀ t ∈ Set.Icc (0:ℝ) 1,
      L*μ*(∑ σ, exp (-t*F σ)) ≤ ∑ σ, F σ*exp (-t*F σ)) :
    (∑ σ, exp (μ-F σ)) ≤ exp ((1-L)*μ)*Fintype.card Ω := by
  let G (t : ℝ) := ∑ σ, exp (t*(L*μ-F σ))
  have derivG (t : ℝ) : HasDerivAt G (∑ σ, exp (t*(L*μ-F σ))*(L*μ-F σ)) t := by
    apply HasDerivAt.fun_sum
    intro σ _
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (L*μ-F σ)).exp
  have dec : AntitoneOn G (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun t _ => (derivG t).continuousAt.continuousWithinAt
    · exact fun t _ => (derivG t).differentiableAt.differentiableWithinAt
    intro t ht
    rw [(derivG t).deriv]
    have e (σ : Ω) : exp (t*(L*μ-F σ))*(L*μ-F σ) =
        exp (t*(L*μ))*(L*μ*exp (-t*F σ) - F σ*exp (-t*F σ)) := by
      rw [show t*(L*μ-F σ)=t*(L*μ)+(-t*F σ) by ring,exp_add]
      ring
    simp_rw [e]
    rw [← mul_sum,sum_sub_distrib,← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr (slope t (interior_subset ht)))
  have h := dec (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [G,one_mul,zero_mul,exp_zero,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (exp_pos ((1-L)*μ)).le)
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [← exp_add]
  congr 1
  ring

theorem local_count_moment {w : Equiv.Perm V → ℝ} {L : ℝ} {b t : ℕ} {I : Type}
    (cv : C ⊆ V) (B : Finset I) (U : I → Finset X) (hv : ∀ i ∈ B, U i ⊆ V)
    (ht : ∀ i ∈ B, (U i).card = t) (tb : t ≤ b)
    (wn : ∀ σ, 0 ≤ w σ) (control : LocalControl V b w L) :
    L*((B.card:ℝ)*((C.card.choose t:ℝ)/V.card.choose t))*(∑ σ, w σ) ≤
      ∑ σ, ((B.filter (fun i => (U i).image (Slots.move σ) ⊆ C)).card:ℝ)*w σ := by
  have one (i : I) (hi : i ∈ B) :
      L*((C.card.choose t:ℝ)/V.card.choose t)*(∑ σ, w σ) ≤
        ∑ σ, if (U i).image (Slots.move σ) ⊆ C then w σ else 0 := by
    have q := local_weighted_hit cv (hv i hi) ((ht i hi).trans_le tb) wn control
    rwa [ht i hi] at q
  have e := sum_le_sum one
  rw [sum_comm (s:=B) (t:=univ),sum_const,nsmul_eq_mul] at e
  refine le_trans (le_of_eq (by ring)) (e.trans_eq ?_)
  exact sum_congr rfl fun σ _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]

#print axioms local_laplace
#print axioms local_count_moment

end Response.Zigzag.Replica.FibreRepair
