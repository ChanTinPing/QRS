module

public import SATReverseDecisionStake
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

def champion (d j : ℕ) : OutRule d := fun t=>action (ticketFactor j t) (paid j t)

theorem champion_meas (d j : ℕ) (t : Shape d) : Measurable (champion d j t) := action_meas _ _

def adapt (E : FullReader Γ) (a : OutRule d) (i : Fin 3) : InRule d i :=
  fun t=>a t ∘ E.F true 3 (fun _=>false) i

theorem adapt_meas (E : FullReader Γ) {a : OutRule d} (ha : ∀ t,Measurable (a t))
    (i : Fin 3) (t : Shape d) : Measurable (adapt E a i t) :=
  (ha t).comp (E.meas _ _ _ _)

theorem adapter_sum (h : CountableFixed d Γ) (n j : ℕ) (E : FullReader Γ)
    {a : OutRule d} (ha : ∀ t,Measurable (a t)) :
    3 * outPay h n j a = ∑ i : Fin 3,inPay h n j i (adapt E a i) := by
  have hs : HasSum (outPiece h n j a)
      (∑ i : Fin 3,Boundary.density * inPay h n j i (adapt E a i)) := by
    refine (hasSum_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3)))=>in_pieces h n j i
      (adapt_meas E ha i)).congr_fun fun t=>?_
    exact objective_screen h E ENNReal.ofReal_ne_top (factor_le j t) (paid_le j t) n (ha t)
  have he := (out_pieces h n j ha).unique hs
  rw [←Finset.mul_sum,mul_comm (3:ℝ),mul_assoc] at he
  exact mul_left_cancel₀ Boundary.density_pos.ne' he

theorem champion_beats (h : CountableBayes d Γ) (n j : ℕ) (E : FullReader Γ)
    (hb : PortBayes Γ true (E.F true)) (i : Fin 3)
    {a : InRule d i} (ha : ∀ t,Measurable (a t)) :
    inPay h.fixed n j i a ≤ inPay h.fixed n j i (adapt E (champion d j) i) := by
  apply le_of_mul_le_mul_left _ Boundary.density_pos
  exact hasSum_le (fun t=>row_optimal h.bary hb (E.meas true) (fun _=>false) i
    ENNReal.ofReal_ne_top (factor_le j t) (paid_le j t) n (ha t))
    (in_pieces h.fixed n j i ha)
    (in_pieces h.fixed n j i (adapt_meas E (champion_meas _ _) i))

#print axioms adapter_sum
#print axioms champion_beats
end Response.SATModel.ReverseReport.Cavity
