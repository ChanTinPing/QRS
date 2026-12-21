module

public import Response.Regular.SelfLoad
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U Q : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def cap (N L : ℕ) : ℝ := 2+N*(1/2:ℝ)^L

include D in
theorem descend {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R Q w)
    (sub : U ⊆ Q) (L : ℕ) (many : Q.card + 4*L ≤ 2*U.card) :
    ∀ i ∈ U, (∑ ω ∈ t, ((branch src R U (r ω) i).card:ℝ)) ≤
      w i * cap (Fintype.card V) L * t.card := by
  induction L generalizing U t with
  | zero =>
    intro i hi
    have e : (Fintype.card V:ℝ) ≤ w i * cap (Fintype.card V) 0 :=
      le_trans (by simp [cap]) (le_mul_of_one_le_left (by unfold cap; positivity) (pos i))
    rw [mul_comm _ (t.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun ω _ => (Nat.cast_le.mpr (card_le_univ _)).trans e
  | succ L ih =>
    intro i hi
    let c := cap (Fintype.card V) L
    have nc : 0 ≤ c := by unfold c cap; positivity
    have u : 0 < (U.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < U.card by omega))
    have step := payment src R pos light sub (by omega) hi nc
    have s : cap (Fintype.card V) (L+1) = 1+c/2 := by unfold c cap; rw [pow_succ]; ring
    rw [D.branch_partition src R hi,s]
    apply le_of_mul_le_mul_left _ u
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Nat.cast_nonneg _))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun j hj => ?_
    have f := D.pin_bound hi hj
    have b : 0 ≤ 1 + Load src R Q w i j * c :=
      add_nonneg zero_le_one (mul_nonneg (load_nn src R (fun a => zero_le_one.trans (pos a)) i j) nc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f b)
    rw [mul_left_comm (1+_)]
    refine mul_le_mul_of_nonneg_left ?_ u.le
    unfold Load
    split
    next h =>
      have sub' : rest U i j ⊆ Q := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
      have hd : (rest U i j).card = U.card-1-1 := by
        rw [rest,card_erase_of_mem hj,card_erase_of_mem hi]
      have d := D.pin i j
      have l := ih d sub' (by omega)
      have e := d.region_mean src R sub' (z:=fun a => w a*c)
        (fun a => mul_nonneg (zero_le_one.trans (pos a)) nc) l (src j)
      rw [← sum_mul] at e
      exact e
    next =>
      simp

end Response.Regular.SelfClass
