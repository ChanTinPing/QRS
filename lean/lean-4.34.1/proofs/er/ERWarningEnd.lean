module

public import ERWarningMarginals
@[expose] public section

/-! The terminal expense is bounded using the ordinary, unweighted
law of the constructed outgoing history. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ} {d : ℝ} {J : Type} [Fintype J] (hk : 2 ≤ k)
  (ν : Probe.Law J) (U : J → ER.Law)

def outgoingLaw (B : (Fin n → J) → J) :=
  SATGraph.push (tensor (fun _ : Fin n => ν)) B

theorem socket_upper (B : (Fin n → J) → J) (p q : J) :
    socketMass hk ν U B (blanks q p) ≤ 2 * μ ν U p * (outgoingLaw ν B).w q := by
  let f (h : Fin n → J) (u : Inputs n) :=
    if B h = q then shoulder hk (U p) none none (message hk u) else 0
  let g (h : Fin n → J) (_ : Inputs n) :=
    (2 * wild (U p)) * (if B h = q then 1 else 0)
  have cf (h) : Continuous (f h) := by
    unfold f
    split
    · exact (shoulder_cont hk _ _ _).comp (continuous_message hk n)
    exact continuous_const
  have le (h u) : f h u ≤ g h u := by
    by_cases he : B h = q
    · simp only [f,g,he,↓reduceIte,mul_one]
      exact (shoulder_bounds hk _ _).2.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (scalar_bounds _).1 (message hk u).property.2) (by norm_num))
    simp [f,g,he]
  refine (mul_le_mul_of_nonneg_left (raw_mono ν U (G:=g) cf (fun _ => continuous_const) le)
    (ν.nonneg p)).trans_eq ?_
  unfold g
  rw [raw_scale]
  simp [raw,outgoingLaw,SATGraph.push,SATGraph.mix,SATGraph.atom,μ]
  ring

variable (hd : 0 < d) (B : Builder J l)

theorem terminal (a : Tag J k) (ha : Macro.emptyPort Prod.swap send a) :
    Macro.terminalRead hd (stars hk ν U B) Prod.swap a ≤
      left ν U a * Macro.pathEndPrice hd (fun j => outgoingLaw ν (B j)) (side a) := by
  rw [justify a ha]
  unfold Macro.terminalRead Macro.palm
  simp only [left,side,blanks,Prod.swap,Macro.pathEndPrice,← Probe.scale]
  apply Probe.mono
  intro j
  let S := sample hk ν U (B j)
  let A := blanks (k:=k) a.2.1 a.1.1
  have eq (b) : avg S (fun w => if (w b).tag = A then (j.val:ℝ) else 0) =
      (j.val:ℝ) * socketMass hk ν U (B j) A := by
    rw [← sample_port hk ν U (B j) A b,← Probe.scale]
    simp only [S,mul_ite,mul_one,mul_zero]
  have read := socket_const S (fun w b => if (w b).tag = A then (j.val:ℝ) else 0) _ eq
  refine le_trans (b:= (j.val:ℝ) * socketMass hk ν U (B j) A) ?_ ?_
  · refine le_of_eq (Eq.trans ?_ read)
    apply congrArg (avg S)
    funext w
    congr 1
    refine sum_congr rfl fun b _ => ?_
    by_cases h : (w b).tag = A <;> unfold A at * <;> simp only [blanks] at h ⊢ <;> simp [h]
  refine (mul_le_mul_of_nonneg_left (socket_upper hk ν U (B j) a.1.1 a.2.1)
    (Nat.cast_nonneg _)).trans_eq ?_
  ring

#print axioms terminal
end Response.ERLower.WordKernel
