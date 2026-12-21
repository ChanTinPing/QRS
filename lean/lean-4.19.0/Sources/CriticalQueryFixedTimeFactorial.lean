module

public import CriticalQueryAdaptiveFactorial
@[expose] public section

/-!
# Three fixed birth indices with multiplicities
At most three occurrences matter. If some births fall in the same batch,
we use that batch's true falling factorial, not a product of identical
Bernoulli variables. Distinct batches may have arbitrary conditional
dependence; bound them from latest to earliest.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

def timedChooseProduct (inc : List X→X→ℕ) (order : ℕ→ℕ) :
    (n : ℕ)→ℕ→List X→Path X n→ℝ
  | 0,_,_,_ => 1
  | n+1,t,h,w => ((inc h w.1).choose (order t):ℝ)*
    timedChooseProduct inc order n (t+1) (w.1::h) w.2

def timedOrder (order : ℕ→ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 0
  | n+1,t => order t+timedOrder order n (t+1)

omit [Fintype X] in
theorem timedChooseProduct_nonneg (inc : List X→X→ℕ) (order : ℕ→ℕ)
    (n t : ℕ) (h : List X) (w : Path X n) :
    0≤timedChooseProduct inc order n t h w := by
  induction n generalizing t h with
  | zero => simp [timedChooseProduct]
  | succ n ih =>
    exact mul_nonneg (by positivity) (ih (t+1) (w.1::h) w.2)

theorem fixed_time_factorial_product (K : List X→FiniteLaw X)
    (inc : List X→X→ℕ) (ord : ℕ→ℕ) (a : ℝ) (ha : 0≤a)
    (h : ∀ hs t, pathMean (K hs) (fun x => ((inc hs x).choose (ord t):ℝ))≤a^(ord t))
    (n t : ℕ) (hs : List X) :
    pathMean (pathLaw K hs n) (timedChooseProduct inc ord n t hs) ≤
      a^(timedOrder ord n t) := by
  induction n generalizing t hs with
  | zero => simp only [pathMean,timedChooseProduct,mul_one,(pathLaw K hs 0).total,timedOrder,pow_zero,le_refl]
  | succ n ih =>
    let c := a^(timedOrder ord n (t+1))
    let f := fun x : X => ((inc hs x).choose (ord t):ℝ)
    have hE :
        pathMean (pathLaw K hs (n+1)) (timedChooseProduct inc ord (n+1) t hs) =
        ∑ x, ((K hs).mass x*f x)*
          pathMean (pathLaw K (x::hs) n) (timedChooseProduct inc ord n (t+1) (x::hs)) := by
      unfold pathMean
      change (∑ w : X×Path X n,
        (K hs).mass w.1*(pathLaw K (w.1::hs) n).mass w.2*
        (f w.1*timedChooseProduct inc ord n (t+1) (w.1::hs) w.2)) = _
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    rw [hE]
    calc
      _ ≤ ∑ x, (((K hs).mass x*f x)*c) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ih (t+1) (x::hs))
          (mul_nonneg ((K hs).nonneg x) (by dsimp [f]; positivity))
      _ = pathMean (K hs) f*c := by rw [pathMean,sum_mul]
      _ ≤ a^(ord t)*c := mul_le_mul_of_nonneg_right (h hs t) (pow_nonneg ha _)
      _ = _ := by rw [timedOrder,pow_add]

theorem timedOrder_as_interval (ord : ℕ→ℕ) (n t : ℕ) :
    timedOrder ord n t = ∑ i ∈ range n, ord (t+i) := by
  induction n generalizing t with
  | zero => simp [timedOrder]
  | succ n ih =>
    rw [timedOrder,ih,sum_range_succ']
    simp only [Nat.add_zero,Nat.succ_eq_add_one]
    have h : (∑ i∈range n,ord (t+1+i)) = ∑ i∈range n,ord (t+(i+1)) :=
      sum_congr rfl fun i _ => congrArg ord (by omega)
    rw [h]
    omega

def tripleMultiplicity (u v w i : ℕ) : ℕ :=
  (if i=u then 1 else 0)+(if i=v then 1 else 0)+(if i=w then 1 else 0)

theorem triple_totalOrder (n u v w : ℕ) (hu : u<n) (hv : v<n) (hw : w<n) :
    timedOrder (tripleMultiplicity u v w) n 0 = 3 := by
  rw [timedOrder_as_interval]
  simp [tripleMultiplicity,sum_add_distrib,hu,hv,hw]

theorem real_triple_time_weight (K : List X→FiniteLaw X) (inc : List X→X→ℕ)
    (a : ℝ) (ha : 0≤a)
    (h : ∀ hs j, j≤3 → pathMean (K hs) (fun x => ((inc hs x).choose j:ℝ))≤expCoeff a j)
    (n u v w : ℕ) (hu : u<n) (hv : v<n) (hw : w<n) (hs : List X) :
    pathMean (pathLaw K hs n) (timedChooseProduct inc (tripleMultiplicity u v w) n 0 hs)≤a^3 := by
  rw [← triple_totalOrder n u v w hu hv hw]
  apply fixed_time_factorial_product K inc _ a ha
  intro H t
  have hd : tripleMultiplicity u v w t≤3 := by
    unfold tripleMultiplicity
    split_ifs <;> norm_num
  apply (h H _ hd).trans
  unfold expCoeff
  have hF : (1:ℝ)≤(tripleMultiplicity u v w t).factorial := by exact_mod_cast Nat.factorial_pos _
  exact div_le_self (pow_nonneg ha _) hF

#print axioms real_triple_time_weight
end
end JSP960.CriticalQuery.Predictable
