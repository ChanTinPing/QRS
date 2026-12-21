module

public import Response.Regular.ResidualBlanks
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ}

def loadCost (k n : ℕ) (p : ℝ) :=
  ((1-k*p)*(1-2*p)^n)*(1+n*((1-k*p)/(1-2*p)))

theorem blank_cost (g : FixedInput C n p) (hp : 0 < 1-2*p)
    (i : Fin (n+1)) {c a : C} (h : c ≠ a) :
    (∑ y, charge p i c a y * blanks y) = loadCost (Fintype.card C) n p := by
  let z := 1-Fintype.card C*p
  have pos : 0 < z := g.letter none
  let w := ∑ y, charge p i c a y
  have e (j) : (∑ y, charge p i c a y * (if y j = none then (1:ℝ) else 0)) =
      if j = i then w else w*(z/(1-2*p)) := by
    have t := single_blank p i j h
    change _ * (if j = i then z else _) = w*z at t
    split
    next u => rw [ite_eq_left u] at t; exact mul_right_cancel₀ pos.ne' t
    next u => rw [ite_eq_right u] at t; rw [← mul_div_assoc]; exact (eq_div_iff hp.ne').mpr t
  simp only [blanks,mul_sum]
  rw [sum_comm,Fin.sum_univ_succAbove _ i]
  simp only [e,↓reduceIte,Fin.succAbove_ne,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold loadCost w z
  rw [charge_sum p i h]
  ring

theorem weighted_hit (g : FixedInput C n p) (hp : 0 < 1-2*p) (i : Fin (n+1)) (c : C) :
    (∑ y, starLaw p y * (if use i c y then
      ((Twin.menu y).card:ℝ) * blanks y else 0)) ≤
      2 * Fintype.card C * loadCost (Fintype.card C) n p / Z p (Fintype.card C) (n+1) := by
  let z := Z p (Fintype.card C) (n+1)
  have step (y) : starLaw p y * (if use i c y then
      ((Twin.menu y).card:ℝ)*blanks y else 0) * z ≤
      2 * ∑ a ∈ univ.erase c, charge p i c a y * blanks y := by
    have nb : 0 ≤ blanks y := sum_nonneg fun _ _ => by split <;> norm_num
    have nn (a) (_ : a ∈ univ.erase c) := mul_nonneg (charge_nn g.letter i c a y) nb
    split
    next h =>
      have t := congrArg Prod.fst h.1
      have hc := (mem_filter.mp h.2).2
      have live := (viable_iff y).mpr ⟨c,hc⟩
      have e : starLaw p y * z = wordMass (plantedLetter C p) y := by
        rw [starLaw,ite_eq_left live,div_mul_cancel₀ _ g.star_pos.ne']
      rw [mul_right_comm,e]
      let m := (Twin.menu y).erase c
      have w (a) (ha : a ∈ m) : wordMass (plantedLetter C p) y = charge p i c a y := by
        have ha' := (mem_filter.mp (mem_of_mem_erase ha)).2
        refine prod_congr rfl fun j _ => ?_
        by_cases r : j = i
        · have u : y i = none := t
          simp [r,u]
        simp [r,ha' j,hc j]
      obtain ⟨a,ha,v⟩ := witness (p:=p) h
      have l : 1 ≤ m.card := by
        have z : signal y = none := by
          apply (signal_spec y live none).mpr
          have b : signal (without y i) = none := congrArg Prod.snd h.1
          have j := (signal_spec _ (valid_without y i live) none).mp b
          unfold gives at j ⊢
          rw [unmarked y i,show y i = none from t,erase_eq_of_notMem (by simp [absent,hardSet])]
          exact j
        by_contra! no
        have r : signal y = some c := by
          apply (signal_hard y live c).mpr
          intro b
          constructor
          · intro u
            by_contra ne
            exact no.not_ge (card_pos.mpr ⟨b,mem_erase.mpr
              ⟨ne,mem_filter.mpr ⟨mem_univ _,u⟩⟩⟩)
          · rintro rfl; exact hc
        rw [z] at r
        contradiction
      have km : ((Twin.menu y).card:ℝ) ≤ 2*m.card := by
        have q : (Twin.menu y).card = m.card+1 := (card_erase_add_one h.2).symm
        exact_mod_cast (show (Twin.menu y).card ≤ 2*m.card by omega)
      have sub : m ⊆ univ.erase c := erase_subset_erase _ (subset_univ _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub fun b hb _ => nn b hb) (by norm_num))
      rw [sum_congr rfl (fun b hb => congrArg (· * blanks y) (w b hb).symm),
        sum_const,nsmul_eq_mul]
      have pos := mul_nonneg ((charge_nn g.letter i c a y).trans_eq v) nb
      linarith only [mul_le_mul_of_nonneg_right km pos]
    next =>
      rw [mul_zero,zero_mul]
      exact mul_nonneg (by norm_num) (sum_nonneg nn)
  rw [le_div_iff₀ g.star_pos,sum_mul]
  refine (sum_le_sum (s:=univ) (fun y _ => step y)).trans ?_
  rw [← mul_sum,sum_comm]
  have e (a) (ha : a ∈ univ.erase c) := blank_cost g hp i (mem_erase.mp ha).1.symm
  rw [sum_congr rfl e,sum_const,nsmul_eq_mul,← mul_assoc]
  have u : 0 < 1-Fintype.card C*p := g.letter none
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_univ _)) (by norm_num)) (by unfold loadCost; positivity)

end Response.Regular.Residual
