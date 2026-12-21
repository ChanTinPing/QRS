module

public import SATDotNorthSignedScalar
public import SATDotRayPrior
public import NorthRayData
@[expose] public section
open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Pack.Batch
open Response.SATSign.Middle.NorthFinite.RayInt
namespace NorthCert.Scalar
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def bits (z k w : ℕ) := (z >>> k) % (2^w)
def fixed (z : ℕ) : ℤ := (bits z 0 96 : ℤ) - 2^95
def fee (z : ℕ) : ℤ := bits z 96 96
def mid (z : ℕ) : ℤ := bits z 192 40
def spans (z : ℕ) : ℕ := bits z 232 8
def state (z j : ℕ) : ℤ := bits z (240+80*j) 40
def root (z j : ℕ) : ℤ := bits z (280+80*j) 40

def test (q : RayBand) (d : RayData) (i : RayIndex) (z : ℕ) : Bool :=
  decide (rowOK 1000000000 373913589 rayY (rayN i) (rayV i) (rayPrice q i)
    (vec128 d.row i.val) (vec128 d.tot i.val) (vec128 d.dif i.val)
    (vec d.t i.val) (rayLo q i) (rayHi q i) (vec d.p i.val) (vec d.m i.val)
    (fixed z) (fee z) (mid z) (spans z) (state z) (root z))

def check (q : RayBand) (d : RayData) (k : ℕ) : List ℕ → Bool
  | [] => true
  | z :: zs => test q d (Fin.ofNat 2496 k) z && check q d (k+1) zs

def bill (xs : List ℕ) := (xs.map fun z => fixed z + fee z).sum
theorem check_append {q : RayBand} {d : RayData} {k j : ℕ} {xs ys : List ℕ}
    (a : check q d k xs) (b : check q d j ys) (h : k+xs.length=j) :
    check q d k (xs ++ ys) := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil,Nat.add_zero] at h; exact h.symm ▸ b
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,List.cons_append] at a ⊢
    simp only [List.length_cons] at h
    exact ⟨a.1,ih a.2 (by omega)⟩

theorem check_get {q : RayBand} {d : RayData} {k : ℕ} {xs : List ℕ}
    (h : check q d k xs) (i : ℕ) (hi : i < xs.length) :
    test q d (Fin.ofNat 2496 (k+i)) xs[i] := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j =>
      have hh := ih h.2 j (Nat.lt_of_succ_lt_succ hi)
      rw [show k+j.succ=k+1+j by omega,List.getElem_cons_succ]
      exact hh

def lookup (xs : List ℕ) (i : RayIndex) := xs[i.val]?.getD 0
theorem bill_eq (xs : List ℕ) (hl : xs.length=2496) :
    bill xs = (∑ i : RayIndex, fixed (lookup xs i)) + ∑ i : RayIndex, fee (lookup xs i) := by
  have e : List.ofFn (lookup xs) = xs := by
    apply List.ext_getElem
    · rw [List.length_ofFn,hl]
    intro i hi hi'
    simp only [List.getElem_ofFn,lookup,List.getElem?_eq_getElem hi',Option.getD_some]
  unfold bill
  conv_lhs => rw [← e]
  rw [List.map_ofFn,List.sum_ofFn,← Finset.sum_add_distrib]
  rfl

theorem from_check {q : RayBand} {d : RayData} {xs : List ℕ}
    (h : check q d 0 xs) (hl : xs.length = 2496) (i : RayIndex) :
    DecodedRayRow (1-decodeZ 1000000000 373913589) rayY (rayY*rayY) (rayY*rayY)
      (rayN i) (rayV i) (rayPrice q i)
      (vec128 d.row i.val) (vec128 d.tot i.val) (vec128 d.dif i.val)
      (vec d.t i.val) (rayLo q i) (rayHi q i) (vec d.p i.val) (vec d.m i.val)
      (fixed (lookup xs i)) (fee (lookup xs i)) := by
  have hi : i.val < xs.length := by rw [hl]; exact i.isLt
  have he : Fin.ofNat 2496 (0+i.val) = i := by
    apply Fin.ext
    change (0+i.val) % 2496 = i.val
    rw [Nat.zero_add,Nat.mod_eq_of_lt i.isLt]
  have ht := check_get h i.val hi
  rw [he] at ht
  simp only [lookup,List.getElem?_eq_getElem hi,Option.getD_some]
  exact row_ok (by decide) (by decide) (of_decide_eq_true ht)

theorem bound {q : RayBand} {d : RayData} {xs : List ℕ} {A : RayIndex → RayIndex → ℤ}
    (h : check q d 0 xs) (hl : xs.length = 2496)
    (hs : ∀ i j, A i j = A j i)
    (hp : RayProducts A (fun i=>vec d.t i.val) (fun i=>vec d.p i.val)
      (fun i=>vec d.m i.val) (fun i=>vec128 d.row i.val)
      (fun i=>vec128 d.tot i.val) (fun i=>vec128 d.dif i.val))
    (K : ℝ) (x : RayIndex → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (decodeZ rayY (rayLo q i)) (decodeZ rayY (rayHi q i))) :
    score (fun i j => decodeZ rayY (A i j)) (fun i => decodeZ (rayY*rayY) (rayPrice q i))
      (fun i => 1/(rayV i:ℝ)) (fun i => decodeZ rayY (rayN i))
      (1-decodeZ 1000000000 373913589) K x ≤ K + decodeZ (rayY*rayY) (bill xs) := by
  have h₀ : (1:ℝ)/2 < 1-decodeZ 1000000000 373913589 := by norm_num [decodeZ]
  have h₁ : 1-decodeZ 1000000000 373913589 ≤ 1 := by norm_num [decodeZ]
  have H := signed_window_upper (Y := rayY) (by decide) h₀ h₁ hs hp (from_check h hl) x hx (K:=K)
  rw [bill_eq xs hl]
  unfold decodeZ at H ⊢
  rw [Int.cast_add,add_div,← add_assoc]
  exact H

#print axioms bound
structure Receipt (q : RayBand) (d : RayData) (xs : List ℕ) (k n : ℕ) (cost : ℤ) : Prop where
  rows : check q d k xs
  size : xs.length = n
  sum : bill xs = cost

theorem merge {q : RayBand} {d : RayData} {xs ys : List ℕ}
    {k n m : ℕ} {a b : ℤ}
    (hx : Receipt q d xs k n a) (hy : Receipt q d ys (k+n) m b) :
    Receipt q d (xs++ys) k (n+m) (a+b) := by
  refine ⟨check_append hx.rows hy.rows (by rw [hx.size]), by rw [List.length_append,hx.size,hy.size],?_⟩
  rw [← hx.sum, ← hy.sum]
  simp only [bill,List.map_append,List.sum_append]

end NorthCert.Scalar
