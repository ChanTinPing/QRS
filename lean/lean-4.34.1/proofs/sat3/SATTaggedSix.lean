module

public import SATTaggedPacked
@[expose] public section

/-!
Every frozen template has the same sign split. The allowance can be
negative; its signed combination with the constant price must first
be certified nonnegative, before constructing these unsigned fields.
-/
namespace Response.SATSign.Tagged.Packing

structure Row where
  one : Nat
  lin : Nat
  quad : Nat
  left : Nat
  middle : Nat
  right : Nat

def Row.pos (C : Row) (u v k : Nat) :=
  C.one + C.quad*(k*k) + C.left*u + C.middle*v

def Row.neg (C : Row) (w k : Nat) :=
  C.lin*k + C.right*w

def Row.wide (C : Row) (L N : Nat) :=
  C.pos L L N + C.neg L N

def arrays (n b : Nat) (u v w : Nat → Nat) : Row :=
  ⟨pack b (fun _ => 1) n,pack b id n,pack b (fun k => k*k) n,
    pack b u n,pack b v n,pack b w n⟩

def leftPacked (T C : Row) : Nat :=
  C.one*T.one+C.quad*T.quad+C.left*T.left+C.middle*T.middle

def rightPacked (T C : Row) : Nat :=
  C.lin*T.lin+C.right*T.right

def tests (b L N : Nat) (T C : Row) : Bool :=
  let m := 2^b*T.one
  decide (C.wide L N < 2^b) &&
    ((m+leftPacked T C-rightPacked T C) &&& m) == m

theorem tests_sound {u v w : Nat → Nat} {b L N : Nat} {C T : Row}
    (hT : T = arrays (N+1) b u v w)
    (hu : ∀ k ≤ N, u k ≤ L) (hv : ∀ k ≤ N, v k ≤ L) (hw : ∀ k ≤ N, w k ≤ L)
    (ht : tests b L N T C = true) :
    ∀ k ≤ N, C.neg (w k) k ≤ C.pos (u k) (v k) k := by
  rw [hT] at ht
  simp only [tests, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  let f k := C.pos (u k) (v k) k
  let g k := C.neg (w k) k
  have hf (k : Nat) (hk : k < N+1) : f k < 2^b := by
    have hh := Nat.le_of_lt_succ hk
    refine lt_of_le_of_lt ?_ ht.1
    exact Nat.le_trans
      (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul hh hh)) _)
        (Nat.mul_le_mul_left _ (hu k hh))) (Nat.mul_le_mul_left _ (hv k hh)))
      (Nat.le_add_right (C.pos L L N) _)
  have hg (k : Nat) (hk : k < N+1) : g k < 2^b := by
    have hh := Nat.le_of_lt_succ hk
    exact lt_of_le_of_lt (Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ hh) (Nat.mul_le_mul_left _ (hw k hh)))
      (Nat.le_add_left (C.neg L N) _)) ht.1
  have he : 2^b*(arrays (N+1) b u v w).one = guards b (N+1) := by
    unfold guards
    change 2^b*pack b (fun _ => 1) (N+1) = _
    rw [← pack_mul]
    simp only [Nat.mul_one]
  have hp : leftPacked (arrays (N+1) b u v w) C = pack b f (N+1) := by
    unfold f Row.pos
    simp only [pack_add,pack_mul]
    have hh : pack b (fun _ => C.one) (N+1) = C.one * pack b (fun _ => 1) (N+1) := by
      rw [← pack_mul]
      simp only [Nat.mul_one]
    rw [hh]
    rfl
  have hn : rightPacked (arrays (N+1) b u v w) C = pack b g (N+1) := by
    unfold g Row.neg
    rw [pack_add,pack_mul,pack_mul]
    rfl
  have h := ht.2
  rw [he,hp,hn] at h
  intro k hk
  exact packed_le hf hg h k (Nat.lt_succ_of_le hk)

#print axioms tests_sound
end Response.SATSign.Tagged.Packing
