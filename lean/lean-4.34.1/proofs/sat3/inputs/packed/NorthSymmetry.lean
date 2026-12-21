module

public import NorthPlan
public import NorthProduction
@[expose] public section
open Response.SATSign.Middle.NorthFinite.Pack.Batch
namespace NorthCert.Sym
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def against (x : List ℕ) (a b : ℕ) : List (List ℕ) → Bool
  | [] => true
  | y::ys => decide (tx (tile b x) = tile a y) && against x a (b+1) ys

def syms (a : ℕ) : List (List ℕ) → Bool
  | [] => true
  | x::xs => against x a a (x::xs) && syms (a+1) xs

theorem against_get {a b : ℕ} {x : List ℕ} {ys : List (List ℕ)}
    (h : against x a b ys) (j : ℕ) (hj : j<ys.length) : tx (tile (b+j) x) = tile a ys[j] := by
  induction ys generalizing j b with
  | nil => simp at hj
  | cons y ys ih =>
    simp only [against,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [show b+j.succ=b+1+j by omega,List.getElem_cons_succ]
      exact ih h.2 j (Nat.lt_of_succ_lt_succ hj)

theorem syms_get {a : ℕ} {xs : List (List ℕ)} (h : syms a xs)
    (i j : ℕ) (hi : i<xs.length) (hj : j<xs.length) (hij : i≤j) :
    tx (tile (a+j) xs[i]) = tile (a+i) xs[j] := by
  induction xs generalizing a i j with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [syms,Bool.and_eq_true] at h
    cases i with
    | zero => exact against_get h.1 j hj
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [show a+i.succ=a+1+i by omega,show a+j.succ=a+1+j by omega,
          List.getElem_cons_succ,List.getElem_cons_succ]
        exact ih h.2 i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem flat_get {xs : List (List ℕ)} (hs : xs.all (fun x=>decide (x.length=32)))
    (i j : ℕ) (hi : i<xs.length) (hj : j<32) :
    (xs.flatten[32*i+j]?).getD 0 = xs[i][j]'(by
      have h := (List.all_eq_true.mp hs) xs[i] (List.getElem_mem hi)
      change decide (xs[i].length=32) = true at h
      rw [of_decide_eq_true h]; exact hj) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hs
    cases i with
    | zero =>
      have hj' : j<x.length := by omega
      simp only [List.flatten_cons,Nat.mul_zero,zero_add,List.getElem?_append_left hj',
        List.getElem?_eq_getElem hj',Option.getD_some,List.getElem_cons_zero]
    | succ i =>
      rw [List.flatten_cons,List.getElem?_append_right (show x.length≤32*i.succ+j by omega),
        show 32*i.succ+j-x.length=32*i+j by omega]
      exact ih hs.2 i (Nat.lt_of_succ_lt_succ hi)

theorem matrix_symm {xs : List (List ℕ)} (hs : xs.all (fun x=>decide (x.length=32)))
    (hlen : xs.length=78) (h : syms 0 xs) (i j : Fin 2496) :
    matrix xs.flatten i j = matrix xs.flatten j i := by
  have ord (u v : Fin 2496) (huv : u.val/32≤v.val/32) :
      matrix xs.flatten u v = matrix xs.flatten v u := by
    have hu : u.val/32 < xs.length := by omega
    have hv : v.val/32 < xs.length := by omega
    have au : u.val%32 < xs[u.val/32].length := by
      have hc := of_decide_eq_true ((List.all_eq_true.mp hs) xs[u.val/32] (List.getElem_mem hu))
      omega
    have av : v.val%32 < xs[v.val/32].length := by
      have hc := of_decide_eq_true ((List.all_eq_true.mp hs) xs[v.val/32] (List.getElem_mem hv))
      omega
    have get (w : Fin 2496) (hw : w.val/32<xs.length) (aw : w.val%32<xs[w.val/32].length) :
        (xs.flatten[w.val]?).getD 0 = xs[w.val/32][w.val%32] := by
      have ha := flat_get hs (w.val/32) (w.val%32) hw (by omega)
      rw [show 32*(w.val/32)+w.val%32=w.val by omega] at ha
      exact ha
    have he := syms_get h _ _ hu hv huv
    simp only [zero_add] at he
    have ht := tx_eq (tile (v.val/32) xs[u.val/32]) (v.val%32) (u.val%32) (by omega) (by omega)
    rw [he,tile_pick _ _ _ _ av (by omega),tile_pick _ _ _ _ au (by omega),
      show 32*(u.val/32)+u.val%32=u.val by omega,show 32*(v.val/32)+v.val%32=v.val by omega] at ht
    unfold matrix signedRow
    rw [get u hu au,get v hv av,ht]
  rcases le_total (i.val/32) (j.val/32) with hij | hji
  · exact ord i j hij
  · exact (ord j i hji).symm

#print axioms matrix_symm
end NorthCert.Sym
