module

public import NorthBytes
public import NorthBatch
public import SATDotNorthSignedWindow
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Pack.Batch
def vec128 (z i : ℕ) : ℤ :=
  let u : ℕ := (z >>> (128*(2495-i))) % (2^128)
  if u<2^127 then (u:ℤ) else (u:ℤ)-(2^128:ℕ)
end Response.SATSign.Middle.NorthFinite.Pack.Batch

open Response.SATSign.Middle.NorthFinite
open Response.SATSign.Middle.NorthFinite.Pack.Batch

namespace NorthCert
structure RayData where
  t : ℕ
  p : ℕ
  m : ℕ
  row : ℕ
  tot : ℕ
  dif : ℕ

def good (d : RayData) : Bool := okQuery d.t && okQuery d.p && okQuery d.m

def agrees (z i : ℕ) (d : RayData) : Bool :=
  decide (ray z d.t d.p d.m = (vec128 d.row i,vec128 d.tot i,vec128 d.dif i))

def one (ds : List RayData) (k z : ℕ) : Bool := okRow z && ds.all (agrees z k)

def check (ds : List RayData) (k : ℕ) : List ℕ → Bool
  | [] => true
  | z::zs => one ds k z && check ds (k+1) zs

theorem check_append {ds : List RayData} {xs ys : List ℕ} {k l : ℕ}
    (a : check ds k xs) (b : check ds l ys) (h : k+xs.length=l) :
    check ds k (xs++ys) := by
  induction xs generalizing k with
  | nil => simp only [List.length_nil,Nat.add_zero] at h; exact h.symm ▸ b
  | cons x xs ih =>
    simp only [check,Bool.and_eq_true,List.cons_append] at a ⊢
    simp only [List.length_cons] at h
    exact ⟨a.1,ih a.2 (by omega)⟩

theorem check_get {ds : List RayData} {xs : List ℕ} {k : ℕ} (h : check ds k xs)
    (i : ℕ) (hi : i<xs.length) : one ds (k+i) xs[i] := by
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

def matrix (xs : List ℕ) (i j : Fin 2496) : ℤ :=
  signedRow (xs[i.val]?.getD 0) j.val

theorem products_of_check {ds : List RayData} {xs : List ℕ} {d : RayData}
    (h : check ds 0 xs) (hl : xs.length=2496) (hd : d∈ds) (hg : good d) :
    RayProducts (matrix xs) (fun i=>vec d.t i.val) (fun i=>vec d.p i.val)
      (fun i=>vec d.m i.val) (fun i=>vec128 d.row i.val) (fun i=>vec128 d.tot i.val)
      (fun i=>vec128 d.dif i.val) := by
  simp only [good,Bool.and_eq_true] at hg
  have eq (i : Fin 2496) :
      (vec128 d.row i.val, vec128 d.tot i.val, vec128 d.dif i.val) =
      ((∑ j : Fin 2496, matrix xs i j * vec d.t j.val),
       (∑ j : Fin 2496, |matrix xs i j| * (vec d.p j.val+vec d.m j.val)),
       (∑ j : Fin 2496, matrix xs i j * (vec d.p j.val-vec d.m j.val))) := by
    have hi : i.val < xs.length := by rw [hl]; exact i.isLt
    have hh := check_get h i.val hi
    simp only [one,Nat.zero_add,Bool.and_eq_true,List.all_eq_true,agrees,decide_eq_true_eq] at hh
    simp only [matrix,List.getElem?_eq_getElem hi,Option.getD_some]
    exact (hh.2 d hd).symm.trans (ray_eq hh.1 hg.1.1 hg.1.2 hg.2)
  exact ⟨fun i=>(Prod.mk.inj (eq i)).1,
    fun i=>(Prod.mk.inj (Prod.mk.inj (eq i)).2).1,
    fun i=>(Prod.mk.inj (Prod.mk.inj (eq i)).2).2⟩

#print axioms products_of_check
end NorthCert
