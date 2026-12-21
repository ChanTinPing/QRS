module

public import SATNullCasteljau
public import Mathlib.Data.List.GetD
@[expose] public section

/-! Dynamic integer subdivision. A row of intermediate averages is
materialized once at each level. -/

namespace Response.SATSign

def casteljauIntRow (xs : List ℤ) : List ℤ :=
  List.zipWith (fun a b=>(a+b)/2) xs xs.tail

theorem casteljauIntRow_length (xs : List ℤ) : (casteljauIntRow xs).length=xs.length-1 := by
  unfold casteljauIntRow
  rw [List.length_zipWith,List.length_tail,min_eq_right (Nat.sub_le _ _)]

private theorem casteljauIntRow_getD (xs : List ℤ) {i : ℕ} (hi : i+1<xs.length) :
    (casteljauIntRow xs).getD i 0=(xs.getD i 0+xs.getD (i+1) 0)/2 := by
  have h₁ : i<(casteljauIntRow xs).length := by rw [casteljauIntRow_length]; omega
  have h₂ : i<xs.length := by omega
  rw [List.getD_eq_getElem _ _ h₁,List.getD_eq_getElem _ _ h₂,List.getD_eq_getElem _ _ hi]
  simp only [casteljauIntRow,List.getElem_zipWith,List.getElem_tail]

theorem casteljauInt_congr {n : ℕ} {f g : ℕ→ℤ} (h : ∀ i≤n, f i=g i) :
    casteljauInt n f=casteljauInt n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by decide)
  | succ n ih =>
    apply ih
    intro i hi
    rw [h i (by omega),h (i+1) (by omega)]

def casteljauLeftList : ℕ→List ℤ→List ℤ
  | 0,xs => [xs.getD 0 0]
  | n+1,xs => xs.getD 0 0::casteljauLeftList n (casteljauIntRow xs)

theorem casteljauLeftList_length (n : ℕ) (xs : List ℤ) : (casteljauLeftList n xs).length=n+1 := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [casteljauLeftList,ih]

theorem casteljauLeftList_getD {n : ℕ} {xs : List ℤ} (h : xs.length=n+1) {i : ℕ} (hi : i≤n) :
    (casteljauLeftList n xs).getD i 0=casteljauInt i (fun j=>xs.getD j 0) := by
  induction n generalizing xs i with
  | zero =>
    have hi' : i=0 := by omega
    subst i
    rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [casteljauLeftList,List.getD_cons_succ,ih (by rw [casteljauIntRow_length,h]; omega) (by omega),
        casteljauInt]
      apply casteljauInt_congr
      intro j hj
      exact casteljauIntRow_getD xs (by omega)

private theorem casteljauInt_reverse (n : ℕ) (f : ℕ→ℤ) :
    casteljauInt n (fun i=>f (n-i))=casteljauInt n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [casteljauInt]
    rw [← ih]
    apply casteljauInt_congr
    intro i hi
    rw [show n+1-(n-i)=i+1 by omega, show n+1-(n-i+1)=i by omega]
    rw [add_comm]

def casteljauRightList (n : ℕ) (xs : List ℤ) : List ℤ :=
  (casteljauLeftList n xs.reverse).reverse

theorem casteljauRightList_length (n : ℕ) (xs : List ℤ) : (casteljauRightList n xs).length=n+1 := by
  simp only [casteljauRightList,List.length_reverse,casteljauLeftList_length]

theorem casteljauRightList_getD {n : ℕ} {xs : List ℤ} (h : xs.length=n+1) {i : ℕ} (hi : i≤n) :
    (casteljauRightList n xs).getD i 0=casteljauInt (n-i) (fun j=>xs.getD (i+j) 0) := by
  rw [casteljauRightList,List.getD_reverse i (by rw [casteljauLeftList_length]; omega),
    casteljauLeftList_length,show n+1-1-i=n-i by omega,
    casteljauLeftList_getD (by rwa [List.length_reverse]) (Nat.sub_le _ _),← casteljauInt_reverse]
  apply casteljauInt_congr
  intro j hj
  rw [List.getD_reverse (n-i-j) (by omega),show xs.length-1-(n-i-j)=i+j by omega]

end Response.SATSign
