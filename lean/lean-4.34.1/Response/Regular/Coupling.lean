module

public import Response.Regular.Displacement
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def Coupling (p : ℝ) (ν : TwoWords C d → ℝ) : Prop :=
  ∀ g : GoodWord C (d+1) → ℝ,
    (∑ x, ν x*g x.1) = ∑ i, starLaw p i.val*g i ∧
    (∑ x, ν x*g x.2) = ∑ i, starLaw p i.val*g i

theorem independent_moment (p : ℝ) (g h : GoodWord C (d+1) → ℝ) :
    (∑ x : TwoWords C d, pairedLaw p x * (g x.1*h x.2)) =
    (∑ i, starLaw p i.val*g i)*(∑ j, starLaw p j.val*h j) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by unfold pairedLaw; ring

theorem independent_coupling {p : ℝ} (hz : 0 < Z p (Fintype.card C) (d+1)) :
    Coupling p (pairedLaw (C:=C) (d:=d+1) p) := by
  intro g
  constructor
  · simpa only [mul_one,good_total hz] using independent_moment p g (fun _ => 1)
  · simpa only [one_mul,mul_one,good_total hz] using independent_moment p (fun _ => 1) g

def countChange (i : GoodWord C (d+1)) := marks (changed i.val)

def firstBound (k n : ℕ) (p : ℝ) :=
  (k:ℝ)*((n:ℝ)*(1-p/(1-p))^(n-1)/(Z p k n/(1-p)^n))

def secondBound (k n : ℕ) (p : ℝ) :=
  (k:ℝ)*((n:ℝ)^2*(1-2*(p/(1-p)))^(n-2)/(Z p k n/(1-p)^n))

theorem good_moments {p : ℝ} (hp : 0 ≤ p) (small : Fintype.card C*p ≤ 1)
    (ht : 3*p ≤ 1) (hz : 0 < Z p (Fintype.card C) (d+1)) :
    (∑ i : GoodWord C (d+1), starLaw p i.val*countChange i) ≤
      firstBound (Fintype.card C) (d+1) p ∧
    (∑ i : GoodWord C (d+1), starLaw p i.val*(countChange i*(countChange i-1))) ≤
      secondBound (Fintype.card C) (d+1) p := by
  obtain ⟨u,v⟩ := star_changes hp small ht hz
  constructor
  · exact (good_sum (C:=C) (d:=d+1) p (fun x => marks (changed x))).trans_le u
  · exact (good_sum (C:=C) (d:=d+1) p (fun x =>
      marks (changed x)*(marks (changed x)-1))).trans_le v

theorem coupled_moment {p : ℝ} {ν : TwoWords C d → ℝ} (c : Coupling p ν)
    (g : GoodWord C (d+1) → ℝ) :
    (∑ x, ν x*(g x.1 + g x.2)) = 2*∑ i, starLaw p i.val*g i := by
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [(c g).1,(c g).2,two_mul]

theorem centre_slice {p : ℝ} {ν : TwoWords C d → ℝ} (c : Coupling p ν)
    (hz : 0 < Z p (Fintype.card C) (d+1)) (a : Option C) :
    let m := ∑ i : GoodWord C (d+1), starLaw p i.val*(if signal i.val = a then 1 else 0)
    (∑ x, (ν x+pairedLaw p x)*(if (centres x).1 = a then 1 else 0)) = 2*m ∧
    (∑ x, (ν x+pairedLaw p x)*(if (centres x).2 = a then 1 else 0)) = 2*m := by
  intro m
  let g := fun i : GoodWord C (d+1) => if signal i.val = a then (1:ℝ) else 0
  have b := independent_coupling hz
  simp only [add_mul,Finset.sum_add_distrib]
  rw [two_mul]
  constructor
  · exact congrArg₂ (·+·) (c g).1 (b g).1
  · exact congrArg₂ (·+·) (c g).2 (b g).2

end Response.Regular
