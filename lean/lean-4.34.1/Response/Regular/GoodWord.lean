module

public import Response.Regular.Changes
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

abbrev GoodWord (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) :=
  {x : Fin d → Option C // 1 ≤ (absent (hardSet C) x).card}

theorem good_sum (p : ℝ) (g : (Fin d → Option C) → ℝ) :
    (∑ x : GoodWord C d, starLaw p x.val * g x.val) =
      ∑ x, starLaw p x * g x := by
  let S := Finset.univ.filter fun x : Fin d → Option C => 1 ≤ (absent (hardSet C) x).card
  have eq := Finset.sum_subtype S (F:=inferInstance) (p:=fun x => 1 ≤ (absent (hardSet C) x).card)
    (fun i => by simp [S]) (fun x => starLaw p x * g x)
  rw [← eq]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro x hx h
  have v : ¬1 ≤ (absent (hardSet C) x).card := fun t => h (Finset.mem_filter.mpr ⟨hx,t⟩)
  rw [starLaw,ite_eq_right v,zero_div,zero_mul]

theorem good_total {p : ℝ} (hz : 0 < Z p (Fintype.card C) d) :
    (∑ x : GoodWord C d, starLaw p x.val) = 1 := by
  simpa using (good_sum (d:=d) (C:=C) p (fun _ => 1)).trans (by simpa using star_total hz)

theorem good_positive {p : ℝ} (hp : 0 < p) (hl : Fintype.card C*p < 1)
    (hz : 0 < Z p (Fintype.card C) d) (x : GoodWord C d) :
    0 < starLaw p x.val := by
  rw [starLaw,ite_eq_left x.property]
  refine div_pos (Finset.prod_pos fun i _ => ?_) hz
  cases x.val i
  · exact sub_pos.mpr hl
  · exact hp

def pairedLaw (p : ℝ) (x : GoodWord C d × GoodWord C d) :=
  starLaw p x.1.val * starLaw p x.2.val

theorem paired_total {p : ℝ} (hz : 0 < Z p (Fintype.card C) d) :
    (∑ x : GoodWord C d × GoodWord C d, pairedLaw p x) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [pairedLaw,← Finset.mul_sum,good_total hz,mul_one]

theorem good_product_sum (p : ℝ) (g : StarPair C d → ℝ) :
    (∑ x : GoodWord C d × GoodWord C d, pairedLaw p x*g (x.1.val,x.2.val)) =
      ∑ x, productStars p x*g x := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have row (x : Fin d → Option C) :
      (∑ y : GoodWord C d, starLaw p x * starLaw p y.val * g (x,y.val)) =
      starLaw p x * (∑ y, starLaw p y * g (x,y)) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    exact congrArg (fun u => starLaw p x*u) (good_sum p (fun y => g (x,y)))
  simp only [pairedLaw,productStars,row]
  rw [good_sum p (fun x => ∑ y, starLaw p y * g (x,y))]
  simp only [mul_assoc, Finset.mul_sum]

theorem valid_ports {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0) :
    PortLaw (pairedLaw p) (fun x : GoodWord C (d+1) × GoodWord C (d+1) =>
      doublePort (x.1.val,x.2.val))
      (fun a b => tensor (q p (Fintype.card C)) p a b * (pairPort p a*pairPort p b)) := by
  intro g
  exact (good_product_sum p (fun x : StarPair C (d+1) =>
    ∑ i, g (doublePort x i).1 (doublePort x i).2)).trans (product_ports fp hz hp hq g)

end Response.Regular
