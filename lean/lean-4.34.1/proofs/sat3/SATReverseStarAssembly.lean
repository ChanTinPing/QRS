module

public import SATReverseStarBudget
public import SATEnergyEdgeJoined
public import SATEnergyStarContract
public import SATEnergyCloseScore
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

namespace Budget
open SAT.Reflection
variable {Γ : SignedReports d}

def VarAccount : Prop :=
  ∀ {d : ℕ} {Γ : SignedReports d} {f : Flag→ℝ} {r : ℕ→ℝ}
    (_h : CountableFixed d Γ), Measurable f → Integrable f edgeFlags →
    ∀ {g : ∀ m n, rawPair m n → ℝ}, (∀ m n, Integrable (g m n) (pairLaw m n)) →
    (∀ m, Summable (fun n => w n * ∫ x,g m n x ∂pairLaw m n)) →
    Summable (fun m => w m * ∑' n, w n * ∫ x,g m n x ∂pairLaw m n) →
    (∀ m : ℕ, Summable (fun n => w n * r (n+m))) →
    Summable (fun m : ℕ => w m * ∑' n, w n * r (n+m)) →
    varPoint Γ f r g → (∑' t, starCharge Γ false t) ≤
      3 * Boundary.density * (∫ z,f z ∂edgeFlags) +
      (∑' m, w m * ∑' n, w n * ∫ x,g m n x ∂pairLaw m n) +
      (∑' m, w m * ∑' n, w n * r (n+m))

def ClauseAccount : Prop :=
  ∀ {d : ℕ} {Γ : SignedReports d} {f : Flag→ℝ} {r : ℕ→ℝ}
    (_h : CountableFixed d Γ), Measurable f → Integrable f edgeFlags →
    ∀ {g : cWorld→ℝ}, Integrable g groundC → clausePoint Γ f r g →
    (∑' t,starCharge Γ true t) ≤ 3 * Boundary.density * (∫ z,f z ∂edgeFlags) +
      Boundary.density * (∫ x,g x ∂groundC) + Boundary.density * r 3

def toll (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    (C : ℝ) (s : Bool) (z : Flag) :=
  flow Γ A B s z + C * leak h K s z

def BothPoints : Prop :=
  ∀ ε : ℝ,0 < ε → ∀ M : ℕ, ∃ C : ℝ,0 ≤ C ∧ ∀ {d : ℕ} {Γ : SignedReports d}
    (h : CountableBayes d Γ) (K : Arms d) {ν κ : SAT.ChannelLaw}
    (A : VPost K ν) (B : CPost K κ),
      varPoint Γ (toll h.fixed A B C true) (err ε M) (fun _ _=> vTrialPrice B) ∧
      clausePoint Γ (toll h.fixed A B C false) (err ε M) (cTrialPrice A)

theorem toll_meas (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    (C : ℝ) (s : Bool) : Measurable (toll h A B C s) :=
  (flow_meas Γ A B s).add (measurable_const.mul (leak_meas h K s))

theorem toll_int (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    (C : ℝ) (s : Bool) : Integrable (toll h A B C s) edgeFlags :=
  (flow_int h A B s).add ((leak_int h K s).const_mul C)

theorem toll_total (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    (C : ℝ) (s : Bool) :
    (∫ z,toll h A B C s z ∂edgeFlags) = flux Γ A B s + C * reportError h K.read s := by
  unfold toll flux
  rw [integral_add (flow_int h A B s) ((leak_int h K s).const_mul C),
    integral_const_mul,leak_total]

set_option maxHeartbeats 750000 in
theorem bid (va : VarAccount) (ca : ClauseAccount)
    (h : CountableFixed d Γ) (A : VPost K ν) (B : CPost K κ)
    {C θ : ℝ} {M : ℕ} (hθ : 0 < θ) (hm : 3 ≤ M)
    (hcut : (∑' m,w m * ∑' n,w n * err θ M (n+m)) ≤ 2*θ)
    (hp : varPoint Γ (toll h A B C true) (err θ M) (fun _ _=> vTrialPrice B) ∧
      clausePoint Γ (toll h A B C false) (err θ M) (cTrialPrice A))
    (hleak : ∀ s,C * reportError h K.read s ≤ θ)
    (hedge : flux Γ A B true + flux Γ A B false + SAT.fee (invLaw ν) (invLaw κ) ≤
      pairCharge Γ + θ) :
    countableFee Γ ≤ physical ν κ + θ * (2 + 10 * Boundary.density) := by
  have hv := va h (toll_meas h A B C true) (toll_int h A B C true)
    (g:=fun _ _=>vTrialPrice B) (vTrialPrice_int B)
    (fun m=>(vTrialPrice_inner B m).summable) (vTrialPrice_outer B).summable
    (inside hθ M) (outside hθ M) hp.1
  have hc := ca h (toll_meas h A B C false) (toll_int h A B C false)
    (g:=cTrialPrice A) (cTrialPrice_int A) hp.2
  rw [toll_total,(vTrialPrice_outer B).tsum_eq] at hv
  rw [toll_total,groundC,cTrialPrice_eq,show err θ M 3 = θ by simp [err,hm]] at hc
  have hd := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (hleak true) (hleak false)) hedge) Boundary.density_pos.le
  unfold countableFee physical
  rw [Fintype.sum_bool]
  linarith only [hv,hc,hd,hcut]

#print axioms bid
end Budget
end Response.SATModel.ReverseReport.Cavity
