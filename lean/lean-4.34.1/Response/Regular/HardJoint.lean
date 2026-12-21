module

public import Response.Regular.SwitchedMass
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}

def jumpOrder : Option C → Option C → ℝ
  | _,none => 0
  | some a,some b => if a = b then 0 else 1
  | none,some _ => 1 - Fintype.card C

def transferLetter (β : ℝ) (a u b : Option C) :=
  (if a = u then 1 else 0) + if u = none then β * jumpOrder a b else 0

def signalJoint (p : ℝ) (i : Fin (d+1)) (a u b : Option C) :=
  ∑ x : Fin (d+1) → Option C, if signal x = a ∧ portPair x i = (u,b) then starLaw p x else 0

theorem hard_joint (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d) (hy : 0 < Y p (Fintype.card C) d)
    (i : Fin (d+1)) (a : C) (u b : Option C) :
    signalJoint p i (some a) u b =
      headTable p d u b * transferLetter (switchRate p (Fintype.card C) d) (some a) u b := by
  unfold signalJoint
  cases u with
  | some j =>
    rw [← selected_site p i,Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases v : 1 ≤ (absent (hardSet C) x).card
    · rw [portPair,changed_output x i v]
      split
      · simp
      · by_cases e : signal x = some j
        · simp [e,transferLetter,eq_comm (a:=j),ite_and]
        · simp [e]
    · simp [starLaw,v]
  | none =>
    cases b with
    | none =>
      simp only [transferLetter,jumpOrder,Option.some_ne_none,↓reduceIte,mul_zero,add_zero]
      refine Finset.sum_eq_zero fun x _ => ?_
      split
      next h =>
        by_cases v : 1 ≤ (absent (hardSet C) x).card
        · have g := (Prod.mk.inj h.2)
          exact ((change_only x i v (by rw [h.1,g.1]; simp)).2.2.1 g.2).elim
        · simp [starLaw,v]
      next => rfl
    | some b =>
      by_cases h : a = b
      · subst b
        simp only [transferLetter,jumpOrder,Option.some_ne_none,↓reduceIte,mul_zero,add_zero]
        refine Finset.sum_eq_zero fun x _ => ?_
        split
        next g => exact (missing_centre x a g.1 i (Prod.mk.inj g.2).2).elim
        next => rfl
      · rw [switched_mass p h,head_formula fp hz,valid_step fp]
        simp only [allowed,plantedLetter,transferLetter,jumpOrder,Option.some_ne_none,h,↓reduceIte,mul_one,zero_add,switchRate]
        have w : 1 - Fintype.card C*p ≠ 0 := by
          intro g
          rw [g,zero_mul] at fp
          exact hy.ne fp
        rw [← fp]
        simp only [div_eq_mul_inv,mul_inv]
        rw [show (1 - Fintype.card C * p) * p * (q p (Fintype.card C))⁻¹ *
            (twoMissing p (Fintype.card C) d * ((1 - Fintype.card C * p)⁻¹ * (Z p (Fintype.card C) d)⁻¹)) =
            ((1 - Fintype.card C * p) * (1 - Fintype.card C * p)⁻¹) *
            (p * twoMissing p (Fintype.card C) d * ((q p (Fintype.card C))⁻¹ * (Z p (Fintype.card C) d)⁻¹)) by ring,
            mul_inv_cancel₀ w,one_mul]

end Response.Regular
