module

public import Response.Regular.SelfTarget
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U Q : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

def hitCap (a : ℝ) (L : ℕ) : ℝ := 2*a+(1/2:ℝ)^L

include D in
theorem target_bound {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R Q w)
    {a : ℝ} (na : 0 ≤ a) (v : V) (small : ((sockets src Q v).card:ℝ) ≤ Q.card/2*a)
    (sub : U ⊆ Q) (L : ℕ) (many : Q.card + 4*L ≤ 2*U.card) :
    ∀ i ∈ U, (∑ ω ∈ t, hit v (branch src R U (r ω) i)) ≤
      w i * hitCap a L * t.card := by
  induction L generalizing U t with
  | zero =>
    intro i hi
    have e : 1 ≤ w i * hitCap a 0 :=
      one_le_mul_of_one_le_of_one_le (pos i) (by simp [hitCap,na])
    rw [mul_comm _ (t.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun ω _ => le_trans (by unfold hit; split <;> norm_num) e
  | succ L ih =>
    intro i hi
    let c := hitCap a L
    have nc : 0 ≤ c := by unfold c hitCap; positivity
    have u : 0 < (U.card:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < U.card by omega))
    have step := target_payment src R pos light sub (by omega) hi nc na v small
    have s : hitCap a (L+1) = a+c/2 := by unfold c hitCap; rw [pow_succ]; ring
    rw [D.hit_partition src R hi v,s]
    apply le_of_mul_le_mul_left _ u
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right step (Nat.cast_nonneg _))
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun j hj => ?_
    have f := D.pin_bound hi hj
    have b : 0 ≤ atSite v (src j) + Load src R Q w i j * c :=
      add_nonneg (by unfold atSite; positivity)
        (mul_nonneg (load_nn src R (fun x => zero_le_one.trans (pos x)) i j) nc)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left f b)
    rw [mul_left_comm (atSite _ _+_)]
    refine mul_le_mul_of_nonneg_left ?_ u.le
    by_cases h : R i j
    · have sub' : rest U i j ⊆ Q := (erase_subset _ _).trans ((erase_subset _ _).trans sub)
      have hd : (rest U i j).card = U.card-1-1 := by
        rw [rest,card_erase_of_mem hj,card_erase_of_mem hi]
      have d := D.pin i j
      have l := ih d sub' (by omega)
      have e := d.hit_mean src R sub' (z:=fun x => w x*c)
        (fun x => mul_nonneg (zero_le_one.trans (pos x)) nc) v l (src j)
      rw [← sum_mul] at e
      rw [Load,ite_eq_left h]
      refine le_trans (le_of_eq ?_) e
      refine sum_congr rfl fun ω hw => ?_
      rw [branch,(mem_filter.mp hw).2,ite_eq_left h]
    refine le_trans ?_ (mul_nonneg b (Nat.cast_nonneg _))
    refine sum_nonpos fun ω hw => ?_
    rw [branch,(mem_filter.mp hw).2,ite_eq_right h]
    simp [hit]

end Response.Regular.SelfClass
