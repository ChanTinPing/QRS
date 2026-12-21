module

public import Response.Regular.SwitchRate
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {a b : C}

theorem switched_event (ne : a ≠ b) (x : Fin (d+1) → Option C) (i : Fin (d+1)) (h : x i = some b) :
    (1 ≤ (absent (hardSet C) x).card ∧ signal x = some a ∧ signal (without x i) = none) ↔
      absent (hardSet C) (without x i) = {some a,some b} := by
  have m := unmarked x i
  rw [h] at m
  constructor
  · rintro ⟨v,e,f⟩
    have r : absent (hardSet C) x = {some a} := (signal_spec x v _).mp e
    rw [m] at r
    have s : 2 ≤ (absent (hardSet C) (without x i)).card :=
      (signal_spec _ (valid_without x i v) _).mp f
    have u : some b ∈ absent (hardSet C) (without x i) := by
      by_contra l
      rw [Finset.erase_eq_of_notMem l] at r
      simp [r] at s
    rw [← Finset.insert_erase u,r,Finset.pair_comm]
  · intro e
    rw [e,Finset.pair_comm,Finset.erase_insert (by simp [Ne.symm ne])] at m
    have v : 1 ≤ (absent (hardSet C) x).card := by simp [m]
    exact ⟨v,(signal_spec x v _).mpr m,(signal_spec _ (valid_without x i v) _).mpr
      (by simp [gives,e,ne])⟩

theorem switched_mass (p : ℝ) (ne : a ≠ b) (i : Fin (d+1)) :
    (∑ x : Fin (d+1) → Option C,
      if signal x = some a ∧ portPair x i = (none,some b) then starLaw p x else 0) =
      p * twoMissing p (Fintype.card C) d / Z p (Fintype.card C) (d+1) := by
  let e := Fin.insertNthEquiv (fun _ : Fin (d+1) => Option C) i
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have m (u : Option C) (x : Fin d → Option C) :
      (if signal (e (u,x)) = some a ∧ portPair (e (u,x)) i = (none,some b)
        then starLaw p (e (u,x)) else 0) =
      if u = some b then
        p * (if absent (hardSet C) x = {some a,some b} then wordMass (plantedLetter C p) x else 0) /
          Z p (Fintype.card C) (d+1) else 0 := by
    have z : e (u,x) i = u := by simp [e,Fin.insertNthEquiv_apply]
    have t : without (e (u,x)) i = x := by ext j; simp [without,e,Fin.insertNthEquiv_apply]
    by_cases r : u = some b
    · subst u
      have g := switched_event ne _ i z
      rw [t] at g
      have w : wordMass (plantedLetter C p) (e (some b,x)) = p * wordMass (plantedLetter C p) x := by
        unfold wordMass
        rw [Fin.prod_univ_succAbove _ i,z]
        simp [e,Fin.insertNthEquiv_apply,plantedLetter]
      simp only [portPair,starLaw,z,t,w,Prod.mk.injEq,eq_self,and_true,↓reduceIte,← g]
      split_ifs <;> first | tauto | ring
    · simp [portPair,z,r]
  simp_rw [m]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]
  have g := exactly_two_missing (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) d
    (by simp [hardSet]) (by simp [hardSet]) (show some a ≠ some b by simp [ne])
  rw [hard_card] at g
  rw [g]

end Response.Regular
