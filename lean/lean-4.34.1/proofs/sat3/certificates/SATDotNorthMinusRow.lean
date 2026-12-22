module

public import SATDotNorthMinusPack
public import NorthBytes
@[expose] public section
namespace Response.SATSign.Middle.NorthFinite.Arms
set_option maxRecDepth 12000
set_option maxHeartbeats 0


def full (i : Idx) (m a : ℕ) := (step i)^[m] a

theorem packet_sum (i : Idx) (m n a : ℕ) :
    packet i (m+1+n) a = packet i m a + B^(m+1)*packet i n (full i (m+1) a) := by
  induction m generalizing a with
  | zero =>
    rw [show 0 + 1 + n = n+1 by omega,packet,packet,pow_one]
    rfl
  | succ m ih =>
    rw [show m.succ+1+n=m+1+n+1 by omega,packet,ih,
      show packet i (m+1) a = a+B*packet i m (step i a) by rfl,
      show full i (m+2) a = full i (m+1) (step i a) by rfl,pow_succ B (m+1)]
    ring

def chunk (i : Idx) : ℕ → ℕ → ℕ
  | 0, a => packet i 6 a
  | n+1, a => packet i 20 a + B^21*chunk i n (full i 21 a)

theorem chunk_eq (i : Idx) (n a : ℕ) : packet i (n*21+6) a = chunk i n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [show n.succ*21+6=20+1+(n*21+6) by omega,packet_sum,ih,chunk]

def quickRow (x : Fin 62) := (List.ofFn fun y : Fin 62 => chunk (x,y) 20 (seed (x,y))).sum

theorem minusRow_eq (x : Fin 62) : minusRow x = quickRow x := by
  exact congrArg (fun f : Fin 62 → ℕ => (List.ofFn f).sum)
    (funext fun y => chunk_eq (x,y) 20 (seed (x,y)))

lemma rows_reshape (f : Idx → ℕ) :
    ∑ i, f i = ((List.ofFn (fun i : Fin 62 => i)).map
      (fun x => (List.ofFn (fun y : Fin 62 => f (x,y))).sum)).sum := by
  simp only [Fintype.sum_prod_type,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

theorem rows_sum :
    packed 426 seed = ((List.ofFn (fun i : Fin 62 => i)).map minusRow).sum :=
  rows_reshape fun i => packet i 426 (seed i)
end Response.SATSign.Middle.NorthFinite.Arms
