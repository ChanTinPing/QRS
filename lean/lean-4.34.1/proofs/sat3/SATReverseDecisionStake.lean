module

public import SATReverseLotteryPartition
public import SATReverseRealWordLot
public import SATReverseOracleSandwich
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {d : ℕ} {Γ : SignedReports d}

abbrev reportTag (a : Letter d) := (edgeLastClause d a.2).1
abbrev bit (a : Letter d) := a.2.2.2

def credit (j : ℕ) (a : Letter d) := keepTilt d a * power j (reportTag a)

theorem credit_mem (j : ℕ) (a : Letter d) : credit j a ∈ Icc 0 baseMiss⁻¹ :=
  ⟨mul_nonneg (keepTilt_bound _).1 (power_mem j _).1,
    (mul_le_of_le_one_right (keepTilt_bound _).1 (power_mem j _).2).trans (keepTilt_bound _).2⟩

def ticketFactor (j : ℕ) (t : Shape d) (a : Letter d) : ℝ≥0∞ :=
  ENNReal.ofReal (if reportTag a = t then credit j a else 0)

def paid (j : ℕ) (t : Shape d) (a : Letter d) : ℝ≥0∞ :=
  ENNReal.ofReal (if bit a then (if reportTag a = t then credit j a else 0) else 0)

theorem factor_le (j : ℕ) (t : Shape d) (a : Letter d) :
    ticketFactor j t a ≤ ENNReal.ofReal baseMiss⁻¹ := by
  refine ENNReal.ofReal_le_ofReal ?_
  split
  · exact (credit_mem j a).2
  · exact (credit_mem j a).1.trans (credit_mem j a).2

theorem paid_le (j : ℕ) (t : Shape d) (a : Letter d) : paid j t a ≤ ticketFactor j t a := by
  unfold paid
  split
  · exact le_rfl
  · rw [ENNReal.ofReal_zero];exact bot_le

abbrev OutRule (d : ℕ) := Shape d → Output d → UnitInterval
abbrev InRule (d : ℕ) (i : Fin 3) := Shape d → Screen d i → UnitInterval

def outPay (h : CountableFixed d Γ) (n j : ℕ) (a : OutRule d) :=
  ∫ x,credit j x * pay n (bit x) (h.reply true x : Measure _) (a (reportTag x)) ∂signedActualEdgeLaw d

def inPay (h : CountableFixed d Γ) (n j : ℕ) (i : Fin 3) (a : InRule d i) :=
  ∫ z,let r := ink d z; credit j (r i) * pay n (bit (r i)) (array h i r) (a (reportTag (r i))) ∂actualClauseSignedWordBase

def outPiece (h : CountableFixed d Γ) (n j : ℕ) (a : OutRule d) (t : Shape d) :=
  objective n (screenSum (h.reply true) (ticketFactor j t)) (screenSum (h.reply true) (paid j t)) (a t)

def inPiece (Γ : SignedReports d) (n j : ℕ) (i : Fin 3) (a : InRule d i) (t : Shape d) :=
  objective n (row Γ true (fun _=>false) i (ticketFactor j t))
    (row Γ true (fun _=>false) i (paid j t)) (a t)

theorem out_pieces (h : CountableFixed d Γ) (n j : ℕ)
    {a : OutRule d} (ha : ∀ t,Measurable (a t)) :
    HasSum (outPiece h n j a) (3*Boundary.density*outPay h n j a) := by
  let _ := realSignedSocketIntensity_finite d
  have hh := ticket_partition (realSignedSocketIntensity d) (fun z=>(h.reply true z : Measure (Output d)))
    n reportTag bit (credit_mem j) ha
  rw [realSignedSocketIntensity,integral_smul_measure,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Boundary.density_pos.le,smul_eq_mul] at hh
  norm_num only [ENNReal.toReal_ofNat] at hh
  refine hh.congr_fun fun t=>?_
  unfold outPiece tickets screenSum ticketFactor paid realSignedSocketIntensity
  apply congrArg₂ (fun u v => objective n u v (a t)) <;> congr 1 <;> funext x <;>
    by_cases he : reportTag x = t <;> simp only [he,ite_true]

theorem in_pieces (h : CountableFixed d Γ) (n j : ℕ) (i : Fin 3)
    {a : InRule d i} (ha : ∀ t,Measurable (a t)) :
    HasSum (inPiece Γ n j i a) (Boundary.density*inPay h n j i a) := by
  have hh := ticket_partition (lot d) (array h i) n (fun r=>reportTag (r i))
    (fun r=>bit (r i)) (fun r=>credit_mem j (r i)) ha
  rw [lot_value] at hh
  refine hh.congr_fun fun t=>?_
  unfold inPiece ticketFactor paid
  rw [row_tickets h i (fun x=>if reportTag x=t then credit j x else 0),
    row_tickets h i (fun x=>if bit x then (if reportTag x=t then credit j x else 0) else 0)]
  unfold tickets
  apply congrArg₂ (fun u v => objective n u v (a t)) <;> congr 1 <;> funext x <;>
    by_cases he : reportTag (x i) = t <;> simp only [he,ite_true]

#print axioms out_pieces
#print axioms in_pieces
end Response.SATModel.ReverseReport.Cavity
