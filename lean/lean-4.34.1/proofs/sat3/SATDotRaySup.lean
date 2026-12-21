module

public import SATDotRayReal
public import Response.SAT.Stable
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law)
open Disk
set_option maxHeartbeats 2000000

variable {ρ σ τ : Law} {M N A B : ChannelLaw}

def Live (A : ChannelLaw) : Prop :=
  ∃ σ : Law, safe σ ∧ Calibrated σ A ∧ ∀ᵐ x ∂A.toMeasure, x.2.val = x.1.val

theorem pure_live (hr : Regular ρ) (hm : calibrated ρ M) : Live (pureArm M) := by
  refine ⟨_,hr.safe_branch 0,hm.step 0,?_⟩
  simp [pureArm,stepLaw]

theorem Live.prod (ha : Live A) (hb : Live B) : Live (merge A B) := by
  obtain ⟨_,sa,ca,ea⟩ := ha
  obtain ⟨_,sb,cb,eb⟩ := hb
  exact ⟨_,sa.mult_push sb,ca.push cb mult_cont mult_affine,
    End.diagonal.push mult_cont End.diagonal.prod ea eb⟩

theorem pure_fee (M A : ChannelLaw) : seriesFee (pureArm M) A = 0 := by
  rw [seriesFee,coupled,pureArm,stepLaw]
  change (∫ p, bill p ∂(Measure.dirac (fullValue,fullValue)).prod A.toMeasure) = 0
  rw [Measure.dirac_prod,integral_map (by fun_prop) (by
    apply Measurable.aestronglyMeasurable
    unfold bill Observation.adjusted lost after before Observation.logCost
    fun_prop)]
  simp [bill,Observation.adjusted,lost,after,before,fullValue,Observation.logCost]

theorem Q_one (M N : ChannelLaw) :
    Q M N (pureArm M) = P M N (pureArm M) (pureArm M) := by
  unfold Q secondMark rate P
  simp only [pure_fee,pure_merge]
  ring

theorem two (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (ha : Live A) : 2*Q M N A ≤ Q M N (pureArm M) + Q M N (merge A A) := by
  obtain ⟨σ,hs,ha,-⟩ := ha
  let f := fun i : Bool => if i then stamp hr hs ha hm hn else
    stamp hr (hr.safe_branch 0) (hm.step 0) hm hn
  have h := marked_pos (fun i => laws (f i)) (fun _ => sign 1)
    (fun i p => (chosen (f i p.1) p.2).sound) (fun i => if i then 1 else -1)
  simp only [Fintype.sum_bool,f,ite_true,Bool.false_eq_true,ite_false,join_marks] at h
  change 0 ≤ 1*1*secondMark 1 M N (merge A A) + 1*(-1)*secondMark 1 M N (merge A (pureArm M)) +
    ((-1)*1*secondMark 1 M N (merge (pureArm M) A) +
      (-1)*(-1)*secondMark 1 M N (merge (pureArm M) (pureArm M))) at h
  rw [pure_merge,pure_merge,merge_pure] at h
  unfold Q
  linarith only [h]

theorem suple (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (bd : BddAbove (Set.range (fun a : {a : ChannelLaw // Live a} => Q M N a.val)))
    (ha : Live A) : Q M N A ≤ P M N (pureArm M) (pureArm M) := by
  let D := Set.range (fun a : {a : ChannelLaw // Live a} => Q M N a.val)
  have hn' : D.Nonempty := ⟨Q M N (pureArm M), ⟨⟨pureArm M,pure_live hr hm⟩,rfl⟩⟩
  have hS {B : ChannelLaw} (h : Live B) : Q M N B ≤ sSup D :=
    le_csSup bd ⟨⟨B,h⟩,rfl⟩
  have he : sSup D ≤ (Q M N (pureArm M) + sSup D)/2 := by
    refine csSup_le hn' ?_
    rintro _ ⟨⟨B,h⟩,rfl⟩
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by
      rw [mul_comm]
      exact le_trans (two hr hm hn h) (add_le_add_right (hS (h.prod h)) _))
  rw [← Q_one M N]
  exact (hS ha).trans (by linarith only [he])

#print axioms suple
end Response.SAT.Reflection.Ray
