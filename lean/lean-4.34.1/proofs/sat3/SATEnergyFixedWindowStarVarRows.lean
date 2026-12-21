module

public import SATEnergyFixedWindowStarSeries
public import SATEnergyFixedWindowStarDualArm
@[expose] public section

/-! The selected row law gives exact conditional billing for every
pair of finite degrees, including empty arms. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def armMask (m n : ℕ) : Kernel (rawPair m n) MarkedPath :=
  rootedVariableMarkedKernel.comap pairStar (pairStar_m m n)
instance (m n : ℕ) : IsMarkovKernel (armMask m n) := by unfold armMask; infer_instance

def netV (Γ : SignedReports d) (m n : ℕ) (x : rawPair m n) :=
  ∫ r,paidWord Γ false (armTicket m n) (actualVariableSignedWord d (pairStar x,r)).2
    ∂rootedVariableMarkedKernel (pairStar x)

theorem true_var_charge (h : CountableFixed d Γ) (m n : ℕ) :
    Integrable (netV Γ m n) (pairLaw m n) ∧
    starCharge Γ false (armTicket m n) =
      (armCost m).toReal * ((armCost n).toReal * ∫ x,netV Γ m n x ∂pairLaw m n) := by
  let a : rawPair m n × MarkedPath → words d (armTicket m n) :=
    fun z=>(actualVariableSignedWord d (pairStar z.1,z.2)).2
  have hm := (actualVariableSignedWord_measurable d).comp
    ((pairStar_m m n).prodMap (measurable_id (α:=MarkedPath)))
  rw [←mul_assoc,←ENNReal.toReal_mul]
  exact paid_layer (μ:=pairLaw m n) (K:=armMask m n) h false (armTicket m n)
    (mul_ne_zero (armKeep m) (armKeep n)) (ENNReal.mul_ne_top (armSmall m) (armSmall n))
    (a:=a) hm (fun F=> v_by_counts F m n)

theorem physical_ticket_bound {f : Flag → ℝ} {err : ℕ → ℝ} {g : ∀ m n, rawPair m n → ℝ}
    (h : CountableFixed d Γ) (hi : Integrable (fun x=>armRevenue f (pairStar x)) (pairLaw m n))
    (hg : Integrable (g m n) (pairLaw m n)) (hp : varPoint Γ f err g) :
    starCharge Γ false (armTicket m n) ≤
      (armCost m).toReal * ((armCost n).toReal * (∫ x,armRevenue f (pairStar x) ∂pairLaw m n) +
        (armCost n).toReal * (∫ x,g m n x ∂pairLaw m n) + (armCost n).toReal * err (n+m)) := by
  obtain ⟨hf,hf'⟩ := true_var_charge h m n
  have ha := integral_mono_ae hf ((hi.add hg).add (integrable_const (err (n+m))))
    (hp m n)
  rw [integral_add' (hi.add hg) (integrable_const _),integral_add' hi hg,integral_const,
    probReal_univ,one_smul] at ha
  rw [hf',←mul_add,←mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

#print axioms physical_ticket_bound
end Response.SATModel.ReverseReport.Cavity
end
