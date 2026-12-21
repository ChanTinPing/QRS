module

public import Response.SATModel.Cost12000
@[expose] public section

namespace Response.SATModel.Field.Mesh

theorem shifted (a j k : ℕ) : interval a (j+k) = interval a j + interval (a+j) k := by
  induction k with
  | zero => rw [interval,add_zero,add_zero]
  | succ k ih =>
    rw [←Nat.add_assoc,interval,ih,interval,add_assoc (interval a _),add_assoc a]
    congr 3; omega

def cubicInteger : ℕ := 925404193449646951438940251905774721113

theorem advance {n u v : ℕ} (hu : interval 0 n = u) (hv : interval n 500 = v) :
    interval 0 (n+500) = u+v := by rw [shifted,hu,zero_add,hv]

theorem exact_cubic : interval 0 12000 = cubicInteger :=
  (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance (advance first_interval c1) c2) c3) c4) c5) c6) c7) c8) c9) c10) c11) c12) c13) c14) c15) c16) c17) c18) c19) c20) c21) c22) c23)

#print axioms exact_cubic
end Response.SATModel.Field.Mesh
