module

public import Response.Regular.HitMoment
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

theorem change_cap (x : Fin (d+1) → Option C) :
    marks (changed x) ≤ Fintype.card C := by
  let S := Finset.univ.filter fun i => changed x i = true
  have g : S.card ≤ (hardSet C).card := by
    refine Finset.card_le_card_of_injOn x ?_ ?_
    · intro i h
      have u := (changed_spec x i (Finset.mem_filter.mp h).2).2.2.1
      cases e : x i with
      | none => exact (u e).elim
      | some a => simp [hardSet]
    · intro i hi j _ e
      exact ((changed_spec x i (Finset.mem_filter.mp hi).2).2.2.2 j e.symm).symm
  rw [hard_card] at g
  unfold marks
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast g

def outputHits (a : Labels C) (x : TwoWords C d) :=
  ∑ i, if (wordPorts x i).1 = a then (1:ℝ) else 0

theorem output_many (x : TwoWords C d)
    (hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ)) :
    ((d+1:ℕ):ℝ)/2 ≤ outputHits (centres x) x := by
  have e (i : Fin (d+1)) :
      (1:ℝ) ≤ (if (wordPorts x i).1 = centres x then (1:ℝ) else 0) +
        (if changed x.1.val i then (1:ℝ) else 0) + (if changed x.2.val i then (1:ℝ) else 0) := by
    unfold wordPorts centres
    rw [paired_mask _ _ x.1.property x.2.property]
    cases changed x.1.val i <;> cases changed x.2.val i <;> simp [mask] <;> split <;> norm_num
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => e i
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Finset.sum_add_distrib,Finset.sum_add_distrib] at g
  have p := change_cap x.1.val
  have q := change_cap x.2.val
  unfold marks at p q
  unfold outputHits
  linarith

omit [Fintype C] [DecidableEq C] in
theorem mask_guard {a b : Labels C} {u : Bool × Bool}
    (hard : hardPair a = true) (e : mask b u = a) : b = a := by
  subst a
  rcases u with ⟨x,y⟩
  cases x <;> cases y <;> simp [hardPair,mask] at hard ⊢

theorem hard_origin (x : TwoWords C d) {a : Labels C}
    (hard : hardPair a = true) (j : Fin (d+1)) (e : (wordPorts x j).1 = a) :
    centres x = a := by
  exact mask_guard hard ((paired_mask (x.1.val,x.2.val) j x.1.property x.2.property).symm.trans e)

end Response.Regular
