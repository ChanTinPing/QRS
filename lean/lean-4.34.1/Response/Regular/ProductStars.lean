module

public import Response.Regular.StarLaw
public import Response.Regular.Planted
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

abbrev StarPair (C : Type*) (d : ℕ) := (Fin d → Option C) × (Fin d → Option C)

def productStars (p : ℝ) (x : StarPair C d) := starLaw p x.1 * starLaw p x.2

def doublePort (x : StarPair C (d+1)) (i : Fin (d+1)) : Labels C × Labels C :=
  ((signal (without x.1 i),signal (without x.2 i)), (x.1 i,x.2 i))

theorem product_site (p : ℝ) (i : Fin (d+1)) (a b : Labels C) :
    fiber (fun x => doublePort x i) (productStars p) (a,b) =
      headTable p d a.1 b.1 * headTable p d a.2 b.2 := by
  unfold fiber
  rw [Fintype.sum_prod_type,← selected_site p i,← selected_site p i,Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : doublePort (x,y) i = (a,b) ↔
      portPair x i = (a.1,b.1) ∧ portPair y i = (a.2,b.2) := by
    cases a
    cases b
    simp only [doublePort,portPair,Prod.mk.injEq]
    tauto
  by_cases g : portPair x i = (a.1,b.1) <;> by_cases h : portPair y i = (a.2,b.2) <;>
    simp only [e,g,h,productStars,true_and,false_and,↓reduceIte,mul_zero,zero_mul]

theorem product_ports {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (hz : 0 < Z p (Fintype.card C) d)
    (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0) :
    PortLaw (productStars p) (doublePort (C:=C) (d:=d))
      (fun a b => tensor (q p (Fintype.card C)) p a b * (pairPort p a*pairPort p b)) := by
  intro g
  conv_lhs => arg 2; ext x; rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (i : Fin (d+1)) := integrate_fiber (fun x => doublePort x i) (productStars p)
    (fun ab => g ab.1 ab.2)
  have row (i : Fin (d+1)) :
      (∑ x, productStars p x * g (doublePort x i).1 (doublePort x i).2) =
      ∑ a, ∑ b, tensor (q p (Fintype.card C)) p a b * (pairPort p a*pairPort p b)*g a b := by
    refine (h i).trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [product_site,planted_tensor fp hz hp hq]
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Response.Regular
