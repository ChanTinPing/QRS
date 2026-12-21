module

public import ERWarningPay
public import ERWarningEnd
@[expose] public section

/-! The true star law satisfies the one-sided path estimates from
only scalar projection and one-step balance of the history experiment. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ} {d : ℝ} {J : Type} [Fintype J] (hk : 2 ≤ k)
  (ν : Probe.Law J) (U : J → ER.Law)

theorem sample_pair_bound {P : ER.Law} (mix : Mixture ν U P)
    (B : (Fin n → J) → J) (b : Fin (n+1)) (p q z : J) (x y : Fin k) (ne : x ≠ y) :
    avg (sample hk ν U B)
      (fun w => Macro.pairAt Prod.swap side (blanks p q) x y (Macro.unitAt z) w b) ≤
        μ ν U p * (4 * μ ν U z *
          ((n:ℝ) * Macro.outsideCost k P (n-1) * (tilt hk ν U B z).w q)) := by
  cases n with
  | zero =>
    have he : b = 0 := by omega
    simp [Macro.pairAt,Macro.through,he]
  | succ n =>
    refine (sample_pair hk ν U B b p q z x y ne).trans_eq ?_
    rw [weight_eq hk ν U mix]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring

variable (hd : 0 < d) (B : Builder J l)

theorem exterior {P : ER.Law} (mix : Mixture ν U P) :
    Macro.Exterior hd (stars hk ν U B) Prod.swap send side (μ ν U) (left ν U) P := by
  refine ⟨fun j => outgoingLaw ν (B j),fun j => tilt hk ν U (B j),
    terminal hk ν U hd B,?_⟩
  intro a ha x y ne z
  rw [justify a ha]
  unfold Macro.pairRead Macro.palm Macro.nextPrice
  simp only [left,side,blanks,← Probe.scale]
  apply Probe.mono
  intro j
  rw [socket_read]
  rw [div_le_iff₀ (by positivity)]
  let r := μ ν U a.1.1 * (4 * μ ν U z *
    ((j.val:ℝ) * Macro.outsideCost k P (j.val-1) * (tilt hk ν U (B j) z).w a.2.1))
  refine le_trans (b:=∑ _ : Fin (j.val+1), r) ?_ ?_
  · exact sum_le_sum fun b _ =>
      sample_pair_bound hk ν U mix (B j) b a.1.1 a.2.1 z x y ne
  simp only [r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  exact le_of_eq (mul_comm _ _)

theorem history {P : ER.Law} (mix : Mixture ν U P) (hs : Stationary hk ν U hd B) :
    Macro.Marginals hd (stars hk ν U B) Prod.swap send side (μ ν U) (left ν U)
      (∑ i, μ ν U i) ∧
    Macro.Exterior hd (stars hk ν U B) Prod.swap send side (μ ν U) (left ν U) P :=
  ⟨marginals hk ν U hd B hs,exterior hk ν U hd B mix⟩

#print axioms history
end Response.ERLower.WordKernel
