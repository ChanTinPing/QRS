module

public import SATNullSchurChartPolynomial
public import SATNullBernsteinControl
@[expose] public section

/-! Kernel-computable signed coefficient tables for the cleared
Schur-node chart polynomial. -/

noncomputable section
namespace Response.SATSign
open Finset

private def addCoeffs {A : Type*} (add : A→A→A) : List A→List A→List A
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => add x y::addCoeffs add xs ys

private def mulCoeffs {A : Type*} (zero : A) (add mul : A→A→A) : List A→List A→List A
  | [], _ => []
  | _, [] => []
  | x::xs, y::ys => addCoeffs add ((y::ys).map (mul x)) (zero::mulCoeffs zero add mul xs (y::ys))

private def horner {A : Type*} (ev : A→ℝ) (t : ℝ) : List A→ℝ
  | [] => 0
  | a::as => ev a+t*horner ev t as

private theorem horner_add {A : Type*} (ev : A→ℝ) (t : ℝ) (add : A→A→A)
    (h : ∀ a b, ev (add a b)=ev a+ev b) (xs ys : List A) :
    horner ev t (addCoeffs add xs ys)=horner ev t xs+horner ev t ys := by
  induction xs generalizing ys with
  | nil => simp [addCoeffs,horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [addCoeffs,horner]
    | cons y ys =>
      simp only [addCoeffs,horner,h,ih]
      ring

private theorem horner_map_scale {A : Type*} (ev : A→ℝ) (t c : ℝ) (f : A→A)
    (h : ∀ a, ev (f a)=c*ev a) (xs : List A) :
    horner ev t (xs.map f)=c*horner ev t xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    simp only [List.map_cons,horner,h,ih]
    ring

private theorem horner_mul {A : Type*} (ev : A→ℝ) (t : ℝ) (zero : A) (add mul : A→A→A)
    (h0 : ev zero=0) (ha : ∀ a b, ev (add a b)=ev a+ev b) (hm : ∀ a b, ev (mul a b)=ev a*ev b)
    (xs ys : List A) :
    horner ev t (mulCoeffs zero add mul xs ys)=horner ev t xs*horner ev t ys := by
  induction xs with
  | nil => simp [mulCoeffs,horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mulCoeffs,horner]
    | cons y ys =>
      rw [mulCoeffs,horner_add _ _ _ ha,horner_map_scale _ _ _ _ (hm x)]
      simp only [horner,h0,zero_add]
      rw [ih]
      simp only [horner]
      ring

structure SchurIntTable where
  rows : List (List ℤ)

private def addRow : List ℤ→List ℤ→List ℤ := addCoeffs (·+·)
private def mulRow : List ℤ→List ℤ→List ℤ := mulCoeffs 0 (·+·) (·*·)

instance : NatCast SchurIntTable := ⟨fun n=>⟨[[(n:ℤ)]]⟩⟩
instance : IntCast SchurIntTable := ⟨fun n=>⟨[[n]]⟩⟩
instance : Add SchurIntTable := ⟨fun a b=>⟨addCoeffs addRow a.rows b.rows⟩⟩
instance : Sub SchurIntTable := ⟨fun a b=>⟨addCoeffs addRow a.rows (b.rows.map (List.map Neg.neg))⟩⟩
instance : Mul SchurIntTable := ⟨fun a b=>⟨mulCoeffs [] addRow mulRow a.rows b.rows⟩⟩

private def tablePow (a : SchurIntTable) : ℕ→SchurIntTable
  | 0 => ((1:ℕ):SchurIntTable)
  | n+1 => tablePow a n*a

instance : Pow SchurIntTable ℕ := ⟨tablePow⟩

def SchurIntTable.eval (a : SchurIntTable) (s x : ℝ) : ℝ :=
  horner (horner (fun n : ℤ=>(n:ℝ)) x) s a.rows

private theorem evalNat (n : ℕ) (s x : ℝ) : ((n:SchurIntTable)).eval s x=(n:ℝ) := by
  change horner _ _ [[(n:ℤ)]]=_
  simp only [horner,Int.cast_natCast,mul_zero,add_zero]

private theorem evalInt (n : ℤ) (s x : ℝ) : ((n:SchurIntTable)).eval s x=(n:ℝ) := by
  change horner _ _ [[n]]=_
  simp only [horner,mul_zero,add_zero]

private theorem evalAddRow (x : ℝ) (a b : List ℤ) :
    horner (fun n : ℤ=>(n:ℝ)) x (addRow a b)=
      horner (fun n : ℤ=>(n:ℝ)) x a+horner (fun n : ℤ=>(n:ℝ)) x b :=
  horner_add _ _ _ (fun a b=>Int.cast_add a b) _ _

private theorem evalAdd (a b : SchurIntTable) (s x : ℝ) : (a+b).eval s x=a.eval s x+b.eval s x :=
  horner_add _ _ _ (evalAddRow x) _ _

private theorem evalSub (a b : SchurIntTable) (s x : ℝ) : (a-b).eval s x=a.eval s x-b.eval s x := by
  change horner _ _ (addCoeffs addRow a.rows (b.rows.map (List.map Neg.neg)))=_
  rw [horner_add _ _ _ (evalAddRow x)]
  have hN (r : List ℤ) : horner (fun n : ℤ=>(n:ℝ)) x (r.map Neg.neg)=
      (-1)*horner (fun n : ℤ=>(n:ℝ)) x r :=
    horner_map_scale _ _ _ _ (fun n=>by simp) _
  rw [horner_map_scale _ _ _ _ hN]
  unfold SchurIntTable.eval
  ring

private theorem evalMulRow (x : ℝ) (a b : List ℤ) :
    horner (fun n : ℤ=>(n:ℝ)) x (mulRow a b)=
      horner (fun n : ℤ=>(n:ℝ)) x a*horner (fun n : ℤ=>(n:ℝ)) x b :=
  horner_mul _ _ _ _ _ Int.cast_zero (fun a b=>Int.cast_add a b) (fun a b=>Int.cast_mul a b) _ _

private theorem evalMul (a b : SchurIntTable) (s x : ℝ) : (a*b).eval s x=a.eval s x*b.eval s x :=
  horner_mul (horner (fun n : ℤ=>(n:ℝ)) x) s [] addRow mulRow rfl (evalAddRow x) (evalMulRow x) a.rows b.rows

private theorem evalPow (a : SchurIntTable) (n : ℕ) (s x : ℝ) : (a^n).eval s x=(a.eval s x)^n := by
  induction n with
  | zero =>
    change ((1:ℕ):SchurIntTable).eval s x=(a.eval s x)^0
    rw [pow_zero,evalNat,Nat.cast_one]
  | succ n ih =>
    change (tablePow a n*a).eval s x=(a.eval s x)^(n+1)
    rw [evalMul,show (tablePow a n).eval s x=(a.eval s x)^n from ih,pow_succ]

private def tableS : SchurIntTable := ⟨[[],[1]]⟩
private def tableX : SchurIntTable := ⟨[[0,1]]⟩

def nullSchurChartTable (row : SchurNullNodeRow) (three : Bool) : SchurIntTable :=
  nullSchurChartPolynomial row three tableS tableX

theorem nullSchurChartTable_eval (row : SchurNullNodeRow) (three : Bool) (s x : ℝ) :
    (nullSchurChartTable row three).eval s x=nullSchurChartPolynomial row three s x := by
  unfold nullSchurChartTable
  rw [nullSchurChartPolynomial_eval (fun a : SchurIntTable=>a.eval s x)
    (fun n=>evalNat n s x) (fun n=>evalInt n s x) (fun a b=>evalAdd a b s x)
    (fun a b=>evalSub a b s x) (fun a b=>evalMul a b s x) (fun a n=>evalPow a n s x)]
  have hs : tableS.eval s x=s := by norm_num [tableS,SchurIntTable.eval,horner]
  have hx : tableX.eval s x=x := by norm_num [tableX,SchurIntTable.eval,horner]
  rw [hs,hx]

def SchurIntTable.coeff (a : SchurIntTable) (i j : ℕ) : ℤ := (a.rows.getD i []).getD j 0

private theorem horner_eq_sum {A : Type*} (ev : A→ℝ) (t : ℝ) (zero : A) (xs : List A) :
    horner ev t xs=∑ i∈range xs.length, ev (xs.getD i zero)*t^i := by
  induction xs with
  | nil => simp [horner]
  | cons a as ih =>
    rw [List.length_cons,sum_range_succ',horner,ih]
    simp only [List.getD_cons_zero,List.getD_cons_succ,pow_zero,mul_one,pow_succ]
    rw [mul_sum]
    simp only [mul_comm t,mul_assoc]
    ring

private theorem horner_pad {A : Type*} (ev : A→ℝ) (t : ℝ) (zero : A) (h0 : ev zero=0)
    (xs : List A) {n : ℕ} (hn : xs.length≤n) :
    horner ev t xs=∑ i∈range n, ev (xs.getD i zero)*t^i := by
  rw [horner_eq_sum ev t zero xs]
  refine sum_subset (range_mono hn) (fun i _ hi=>?_ )
  have h : xs.length ≤ i := by simp only [mem_range] at hi; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none h,Option.getD_none,h0,zero_mul]

theorem SchurIntTable.eval_eq_monomialRect (a : SchurIntTable) {n m : ℕ}
    (hn : a.rows.length≤n+1) (hm : ∀ i∈range (n+1), (a.rows.getD i []).length≤m+1) (s x : ℝ) :
    a.eval s x=nullMonomialRect n m a.coeff s x := by
  unfold SchurIntTable.eval nullMonomialRect
  rw [horner_pad _ s [] rfl a.rows hn]
  apply sum_congr rfl
  intro i hi
  rw [horner_pad _ x 0 Int.cast_zero (a.rows.getD i []) (hm i hi),sum_mul]
  apply sum_congr rfl
  intro j _
  unfold SchurIntTable.coeff
  ring

end Response.SATSign
