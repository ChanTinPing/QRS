module

public import Response.Regular.ResidualCharge
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.Residual

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {p : ℝ}

def use (i : Fin (n+1)) (c : C) (y : StarWord C (n+1)) :=
  wordLabel y i = (none,none) ∧ c ∈ Twin.menu y

theorem witness {i : Fin (n+1)} {c : C} {y : StarWord C (n+1)} (h : use i c y) :
    ∃ a ∈ univ.erase c, charge p i c a y = wordMass (plantedLetter C p) y := by
  have t : y i = none := congrArg Prod.fst h.1
  have u : signal (without y i) = none := congrArg Prod.snd h.1
  have eq : absent (hardSet C) y = absent (hardSet C) (without y i) := by
    rw [unmarked y i,t,erase_eq_of_notMem]
    simp [absent,hardSet]
  have hc := (mem_filter.mp h.2).2
  have live := (viable_iff y).mpr ⟨c,hc⟩
  have z : signal y = none := by
    apply (signal_spec y live none).mpr
    have g := (signal_spec _ (valid_without y i live) none).mp u
    unfold gives at g ⊢
    rw [eq]
    exact g
  have other : ∃ a, a ≠ c ∧ ∀ j, y j ≠ some a := by
    by_contra! no
    have r : signal y = some c := by
      refine (signal_hard y ((viable_iff y).mpr ⟨c,hc⟩) c).mpr fun a => ?_
      constructor
      · intro w
        by_contra l
        obtain ⟨j,e⟩ := no a l
        exact w j e
      · rintro rfl
        exact hc
    rw [z] at r
    contradiction
  obtain ⟨a,ne,ha⟩ := other
  refine ⟨a,mem_erase.mpr ⟨ne,mem_univ _⟩,prod_congr rfl fun j _ => ?_⟩
  by_cases e : j = i
  · simp [e,t]
  simp [e,ha j,hc j]

theorem use_bound (g : FixedInput C n p) (i : Fin (n+1)) (c : C) :
    (∑ y, if use i c y then starLaw p y else 0) ≤
      (Fintype.card C:ℝ) * ((1-Fintype.card C*p)*(1-2*p)^n) / Z p (Fintype.card C) (n+1) := by
  have z := g.star_pos
  rw [le_div_iff₀ z,sum_mul]
  have t (y) : (if use i c y then starLaw p y else 0) * Z p (Fintype.card C) (n+1) ≤
      ∑ a ∈ univ.erase c, charge p i c a y := by
    have nn (a) (_ : a ∈ univ.erase c) := charge_nn g.letter i c a y
    split
    · rename_i h
      obtain ⟨a,ha,w⟩ := witness (p:=p) h
      rw [starLaw,div_mul_cancel₀ _ z.ne']
      split
      · rw [← w]
        exact single_le_sum nn ha
      · exact sum_nonneg nn
    · rw [zero_mul]
      exact sum_nonneg nn
  refine (sum_le_sum (s:=univ) (fun y _ => t y)).trans ?_
  rw [sum_comm]
  have eq (a) (ha : a ∈ univ.erase c) := charge_sum p i (mem_erase.mp ha).1.symm
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  have q : 0 ≤ 1-2*p := by
    have s := g.letter none
    rw [plantedLetter] at s
    have hp : 0 < p := g.letter (some c)
    have k : 2 ≤ (Fintype.card C:ℝ) := by exact_mod_cast g.many
    nlinarith
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
    (mul_nonneg (g.letter none).le (pow_nonneg q _))

end Response.Regular.Residual
