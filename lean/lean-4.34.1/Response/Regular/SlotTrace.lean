module

public import Response.Regular.SlotSafe
@[expose] public section

open Real Finset Matrix Response.Regular.Pivot Response.Regular.Mesh
open scoped Matrix Kronecker
noncomputable section
namespace Response.Regular.Slot
variable {X A : Type} [Fintype X] [Fintype A] [DecidableEq A] {n d : ℕ}
    {f : X → Fin (n+1) → A × A} {H : A → A → ℝ} {o : A}
    {p : X → ℝ} {L : A → ℝ} {z q : ℝ} (g : Base f p H L z q)

variable {C : Type} [Fintype C] [DecidableEq C] {r : ℝ} (a : FixedInput C n r)

include a

theorem trace_limit : (limitRow C n r).trace = 1 := by
  simpa only [Matrix.trace,Matrix.diag_apply,limitRow,project_entry,mul_comm (live _ _)]
    using live_total (single_base a)

theorem power (hn : 0 < n) (j : ℕ) :
    (step C n r)^(j+1) = (reduced C n r)^(j+1) + limitRow C n r := by
  let K := step C n r
  let Z := reduced C n r
  let W := limitRow C n r
  have eq : K = Z + W := (sub_add_cancel K W).symm
  have b : Z * W = 0 ∧ W * Z = 0 := vanish (single_base a)
    (head_reversal a.equation a.norm) hn
  have c : W*W = W := idempotent (single_base a)
  change K^(j+1) = Z^(j+1)+W
  induction j with
  | zero => simpa using eq
  | succ j ih =>
    rw [pow_succ K (j+1),ih,eq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
      b.2,c,zero_add,pow_succ Z j,Matrix.mul_assoc _ Z W,b.1,Matrix.mul_zero,add_zero]
    rw [pow_succ Z (j+1),pow_succ Z j]

theorem trace_step (hn : 0 < n) {x : Labels C → ℝ} (F : Flag (reduced C n r) x) (j : ℕ) :
    Matrix.trace ((step C n r)^(j+1)) = 1 + traceExcess x j := by
  rw [power a hn,Matrix.trace_add,F.trace,trace_limit a,add_comm]

theorem matched (hn : 0 < n) {x : Labels C → ℝ} (F : Flag (reduced C n r) x)
    (lin : ∀ i, n*x i < 1) (sq : ∀ i j, |n*x i*x j| < 1) :
    let T := wordPorts (d:=n) (C:=C)
    let P := singlePort (n:=n) (C:=C)
    constant T (pairedLaw r) (Low.reference r) /
      (constant P (fun y => starLaw r y.val) (headTable r n))^2 =
        exp (-Real.log (pairDet n x)/2) := by
  intro T P
  have h := (flag_positive F lin sq (s:=n) ⟨Nat.cast_nonneg _,le_rfl⟩).1
  unfold constant T
  rw [double_det a hn,squareDet,F.pair]
  exact determinant_ratio n x sq h

end Response.Regular.Slot
