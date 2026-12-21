module

public import Response.Regular.DefectiveAvoidance
public import Response.Regular.ScarceBound
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k M d : ℝ}

theorem scarce_avoidance (a : Labels C) (hard : hardPair a = true)
    (g : Labels C → ℝ) (ng : ∀ x, 0 ≤ g x) (unit : ∑ x, g x = 1)
    (hm : 0 ≤ M) (hd : 0 ≤ d) (card : (Fintype.card C:ℝ) = k) :
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      M^(I.card+J.card)*exp (-d*(1-avoidPair Prod.fst Prod.snd g I J))) ≤
      (1+M)^(scarce a g k) * (2*exp (k*((1+M)^2*exp (-d*((9/10)/k))))) := by
  let B := deficient (alternatives a.1) (fun i => ∑ j, g (i,j)) k
  let D := deficient (alternatives a.2) (fun j => ∑ i, g (i,j)) k
  have l (i) (h : i ∈ alternatives a.1 \ B) :
      (9/10)/k ≤ ∑ x : Labels C, if x.1 = i then g x else 0 := by
    obtain ⟨hi,n⟩ := Finset.mem_sdiff.mp h
    have r : (9/10)/k ≤ ∑ j, g (i,j) :=
      le_of_not_gt fun u => n (Finset.mem_filter.mpr ⟨hi,u⟩)
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa using r
  have r (j) (h : j ∈ alternatives a.2 \ D) :
      (9/10)/k ≤ ∑ x : Labels C, if x.2 = j then g x else 0 := by
    obtain ⟨hj,n⟩ := Finset.mem_sdiff.mp h
    have u : (9/10)/k ≤ ∑ i, g (i,j) :=
      le_of_not_gt fun v => n (Finset.mem_filter.mpr ⟨hj,v⟩)
    rw [Fintype.sum_prod_type]
    simpa using u
  have e := defective_avoidance Prod.fst Prod.snd g ng unit
    (Finset.erase_subset a.1 (hardSet C)) (Finset.erase_subset a.2 (hardSet C)) B D l r hm hd
  rw [hard_card,card] at e
  have both : starSets a.1 = (alternatives a.1).powerset ∧
      starSets a.2 = (alternatives a.2).powerset := by
    rcases a with ⟨i,j⟩
    cases i <;> cases j <;> simp [hardPair,starSets] at hard ⊢
  rw [both.1,both.2]
  exact e

end Response.Regular
