module

public import Response.QRS.Gram.Binary
@[expose] public section

/-!
# A lossless relabelling can amplify *both* Gram comparisons

The compatibility table still rejects hard/hard after the exchange. It is
not relabelled along with the response. The raw test uses two interior
records. The calibrated comparison is full revelation against no revelation
at one prior, conditioning after the update in the actual likelihood cost.
-/
noncomputable section
namespace Response.QRS.Gram.Binary
open Matrix Real

def exchange : Mat := table 0 1 1 0

theorem exchange_valid : (∀ i j, 0 ≤ exchange i j) ∧
    (∀ j, (∑ i, exchange i j) = 1) ∧ ¬Test exchange := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [exchange,table]
  · intro j
    fin_cases j <;> norm_num [exchange,table,Fin.sum_univ_two]
  rw [exchange,test_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

def record (u : ℝ) : Vec := ![u,1-u]
def signs : Vec := ![1,-1]
def pair : Fin 2 → Vec := ![record (1/4),record (1/2)]

theorem raw_example :
    (∑ i, signs i) = 0 ∧
    energy (logCost (form compat)) signs pair = log (49/45) ∧
    energy (logCost (form compat)) signs (fun i => exchange *ᵥ pair i) = log (25/21) := by
  refine ⟨by norm_num [signs,Fin.sum_univ_two],?_,?_⟩
  · rw [show (49:ℝ)/45=(7/8)^2/((15/16)*(3/4)) by norm_num,
      log_div (by norm_num) (by norm_num),log_pow,log_mul (by norm_num) (by norm_num)]
    norm_num [energy,cross,logCost,form,compat,signs,pair,record,dotProduct,mulVec,Fin.sum_univ_two]
    ring
  rw [show (25:ℝ)/21=(5/8)^2/((7/16)*(3/4)) by norm_num,
    log_div (by norm_num) (by norm_num),log_pow,log_mul (by norm_num) (by norm_num)]
  norm_num [energy,cross,logCost,form,compat,signs,pair,record,dotProduct,mulVec,
    Fin.sum_univ_two,exchange,table]
  ring

theorem raw_failure :
    energy (logCost (form compat)) signs pair <
      energy (logCost (form compat)) signs (fun i => exchange *ᵥ pair i) := by
  rw [raw_example.2.1,raw_example.2.2]
  exact log_lt_log (by norm_num) (by norm_num)

def reports : Fin 3 → Vec := ![record 1,record 0,record (1/3)]
def prior : Unit → Vec := fun _ => record (1/3)
def label : Fin 3 → Unit := fun _ => ()
def diff : Fin 3 → ℝ := ![1/3,2/3,-1]

theorem calibrated (k : Fin 2) (F : Unit → ℝ) :
    ∑ i, diff i * reports i k * F (label i) = 0 := by
  fin_cases k <;> norm_num [diff,reports,record,label,Fin.sum_univ_three]

theorem retained_record (u : ℝ) : retained exchange (record u) = 1 := by
  simp [retained,record,exchange,table,mulVec,dotProduct,Fin.sum_univ_two]

theorem moved (u : ℝ) : update exchange (record u) = record (1-u) := by
  rw [update,retained_record,inv_one,one_smul]
  ext i
  fin_cases i <;> simp [exchange,table,record,mulVec,dotProduct,Fin.sum_univ_two]

def after (i : Fin 3) := diff i * (retained exchange (reports i) / retained exchange (prior (label i)))

theorem no_reweight : after = diff := by
  ext i
  fin_cases i <;> simp [after,reports,prior,retained_record]

def beforeCost := energy (likelihoodCost compat label reports prior) diff id
def afterCost := energy (likelihoodCost compat label (update exchange ∘ reports)
  (update exchange ∘ prior)) after id

theorem before_eq : beforeCost = log (8/9) - (1/2) * log (2/3) := by
  norm_num [beforeCost,energy,cross,likelihoodCost,entropy,form,compat,diff,label,prior,
    reports,record,dotProduct,mulVec,Fin.sum_univ_three,Fin.sum_univ_two]
  ring_nf
  rw [show (9:ℝ)/8=(8/9:ℝ)⁻¹ by norm_num,show (3:ℝ)/4=(2/3)/(8/9) by norm_num,
    log_inv,log_div (show (2:ℝ)/3 ≠ 0 by norm_num) (by norm_num)]
  ring

theorem after_eq : afterCost = log (5/9) - (4/5) * log (1/3) := by
  have hr : update exchange ∘ reports = (![record 0,record 1,record (2/3)] : Fin 3 → Vec) := by
    funext i
    fin_cases i <;> simp [reports,moved]
    norm_num
  rw [afterCost,no_reweight,hr]
  simp only [energy,cross,id_eq,likelihoodCost,Function.comp_apply,prior,Fin.sum_univ_three,moved]
  norm_num [entropy,form,compat,diff,label,record,dotProduct,mulVec,Fin.sum_univ_two]
  ring_nf
  rw [show (9:ℝ)/5=(5/9:ℝ)⁻¹ by norm_num,show (3:ℝ)/5=(1/3)/(5/9) by norm_num,
    log_inv,log_div (show (1:ℝ)/3 ≠ 0 by norm_num) (by norm_num)]
  ring

theorem selected_failure : beforeCost < afterCost := by
  rw [before_eq,after_eq]
  have h : log ((8/9)^10 * (1/3)^8) < log ((5/9)^10 * (2/3)^5) :=
    log_lt_log (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num),log_mul (by norm_num) (by norm_num),
    log_pow,log_pow,log_pow,log_pow] at h
  push_cast at h
  linarith only [h]

end Response.QRS.Gram.Binary
#print axioms Response.QRS.Gram.Binary.exchange_valid
#print axioms Response.QRS.Gram.Binary.raw_failure
#print axioms Response.QRS.Gram.Binary.calibrated
#print axioms Response.QRS.Gram.Binary.no_reweight
#print axioms Response.QRS.Gram.Binary.selected_failure
