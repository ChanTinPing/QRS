module

public import ERResidualCut
public import Response.ERLower.SingleOpen
@[expose] public section

/-! Charge the raw empirical predictor directly. Since the
test uses the actual old rows, the centering distance is zero. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {I S L W U V F : Type} {rev : A → A} {h t : ℕ}
  [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype F]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)

omit [Fintype L] [Fintype I] [Nonempty I] in
theorem pin_average (T : ℕ) [NeZero T] (f : Probe.Law W → ℝ) :
    avg (pinHistory M T) (fun a => f (pinBelief M a)) =
      (T : ℝ)⁻¹ * scan (uniform (S × A)) M.window.query f T M.base := by
  rw [pinHistory,avg_stacked]
  change avg (uniform (Fin T)) (fun t =>
    informed M.base (pins (uniform (S × A)) M.window.query t.val) f) = _
  rw [← scan_transcripts]
  simp only [avg,Probe.uniform,Fintype.card_fin,← mul_sum]
  exact congrArg (fun u => (T : ℝ)⁻¹ * u) (Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    informed M.base (pins (uniform (S × A)) M.window.query t) f) T)

def rawError (p : Probe.Law A) (P : Packet A F t) (letter : F → A)
    (test : UnitTest A) (v : Probe.Law W) :=
  |P.actual letter test M.window.table M.words v -
    P.predict letter test p.w (fun i => (M.empirical v i).w)|

theorem raw_charge (p : Probe.Law A) (P : Packet A F t) (letter : F → A)
    (test : UnitTest A) (T : ℕ) {ρ ε C : ℝ} (near : M.RelativeStock p ρ)
    (hp : ∀ a, 0 < p.w a) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hc : ∀ a : Fin t → A, Response.SATGraph.normalizer p.w a ≤ C) :
    let D := (Fintype.card (S×A):ℝ)/Fintype.card I
    4*ε^3*scan (uniform (S×A)) M.window.query (rawError M p P letter test) T M.base ≤
      3*(C*(4*ε^3*T*(t*ρ+2*((t:ℝ)^2/Fintype.card I))+t*(D+3*T*ε^4))) := by
  let D := (Fintype.card (S×A):ℝ)/Fintype.card I
  let R := fun (v : Probe.Law W) i => (M.empirical v i).w
  have hr (v) : rowBound (R v) :=
    fun i a => ⟨(M.empirical v i).nonneg a,max_one (M.empirical v i) a⟩
  have exactRow (v i a) : |prob v (M.window.table.tests M.words (i,a)) - R v i a| ≤ 0 := by
    simp only [R,M.empirical_entry,sub_self,abs_zero,le_refl]
  have pred := P.predicted_scan letter test M.window.table M.words M.covered_pins M.base p.w
    (fun a => ⟨hp a,max_one p a⟩) R hr exactRow (fun _ => hc _) hε (T:=T)
  have bill := M.window.table.packet_tariff M.words P M.base p.w
    (T:=T) (K:=1) (r:=1) (fun w a => M.stock_read p near a w) hC hc hε (show 0≤D by positivity)
  simp only [Tables.charge,tariff,Response.SATGraph.price,Real.log_one,abs_zero,add_zero,one_mul,mul_one] at bill
  simp only [mul_zero,add_zero] at pred
  exact pred.trans (mul_le_mul_of_nonneg_left (le_of_add_le_add_right bill) (by norm_num))

private theorem cancel_charge {ε C x D T R t : ℝ}
    (pos : 0 < ε) (hT : 0 < T) (hC : 0 ≤ C) (ht : 0 ≤ t)
    (cost : 4*ε^3*x ≤ 3*(C*(4*ε^3*T*R+t*(D+3*T*ε^4))))
    (bound : D ≤ 2*T*ε^4) :
    T⁻¹*x ≤ 3*C*(R+t*(2*ε)) := by
  rw [← div_eq_inv_mul,div_le_iff₀ hT]
  apply le_of_mul_le_mul_left _ (show 0<4*ε^3 by positivity)
  refine cost.trans ?_
  have le : D + 3*T*ε^4 ≤ 8*T*ε^4 := by linarith only [bound,show 0 ≤ T*ε^4 by positivity]
  calc
    _ ≤ 3*(C*(4*ε^3*T*R+t*(8*T*ε^4))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left le ht) _) hC) (by norm_num)
    _ = _ := by ring

theorem raw_average (p : Probe.Law A) (P : Packet A F t) (letter : F → A)
    (test : UnitTest A) (T : ℕ) [NeZero T] {ρ ε C : ℝ} (near : M.RelativeStock p ρ)
    (hp : ∀ a, 0 < p.w a) (hε : 0 < ε) (hC : 0 ≤ C)
    (hc : ∀ a : Fin t → A, Response.SATGraph.normalizer p.w a ≤ C)
    (bound : (Fintype.card (S×A):ℝ)/Fintype.card I ≤ 2*T*ε^4) :
    avg (pinHistory M T) (fun a => rawError M p P letter test (pinBelief M a)) ≤
      3*C*(t*ρ + 2*((t:ℝ)^2/Fintype.card I) + t*(2*ε)) := by
  rw [pin_average M T (rawError M p P letter test)]
  exact cancel_charge hε (by exact_mod_cast NeZero.pos T) hC (by positivity)
    (raw_charge M p P letter test T near hp hε.le hC hc) bound

#print axioms raw_average
end Response.ERLower.Macro
