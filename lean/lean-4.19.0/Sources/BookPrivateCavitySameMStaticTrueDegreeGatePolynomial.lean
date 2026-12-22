module

public import BookPrivateCavitySameMStaticTrueDegreeGateGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- Independent same-parameter gates on a genuinely finite occurrence
roster. The payoff may already average all positive clocks. -/
def degreeGateMean (q : Finset ι→ℝ) : List ι→Finset ι→ℝ→ℝ
  | [],S,_=>q S
  | x::A,S,a=>(1-a)*degreeGateMean q A S a+a*degreeGateMean q A (insert x S) a

def degreeGateSlope (q : Finset ι→ℝ) : List ι→Finset ι→ℝ→ℝ
  | [],_,_=>0
  | x::A,S,a=>degreeGateMean q A (insert x S) a-degreeGateMean q A S a+
    (1-a)*degreeGateSlope q A S a+a*degreeGateSlope q A (insert x S) a

def degreeGateCurv (q : Finset ι→ℝ) : List ι→Finset ι→ℝ→ℝ
  | [],_,_=>0
  | x::A,S,a=>2*(degreeGateSlope q A (insert x S) a-degreeGateSlope q A S a)+
    (1-a)*degreeGateCurv q A S a+a*degreeGateCurv q A (insert x S) a

theorem degree_gate_mean_hasDerivAt (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) (a : ℝ) :
    HasDerivAt (degreeGateMean q A S) (degreeGateSlope q A S a) a := by
  induction A generalizing S with
  | nil => exact hasDerivAt_const _ _
  | cons x A ih =>
    have h := (((hasDerivAt_id a).const_sub (1:ℝ)).mul (ih S)).add
      ((hasDerivAt_id a).mul (ih (insert x S)))
    convert h using 1
    · rfl
    simp only [degreeGateSlope,id_eq]
    ring

theorem degree_gate_slope_hasDerivAt (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) (a : ℝ) :
    HasDerivAt (degreeGateSlope q A S) (degreeGateCurv q A S a) a := by
  induction A generalizing S with
  | nil => exact hasDerivAt_const _ _
  | cons x A ih =>
    have h := (((degree_gate_mean_hasDerivAt q A (insert x S) a).sub
      (degree_gate_mean_hasDerivAt q A S a)).add
      (((hasDerivAt_id a).const_sub (1:ℝ)).mul (ih S))).add
      ((hasDerivAt_id a).mul (ih (insert x S)))
    convert h using 1
    · rfl
    simp only [degreeGateCurv,id_eq]
    ring

@[simp] theorem degree_gate_mean_zero (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) :
    degreeGateMean q A S 0=q S := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [degreeGateMean,ih]

theorem degree_gate_mean_one (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) :
    degreeGateMean q A S 1=q (S∪A.toFinset) := by
  induction A generalizing S with
  | nil => simp [degreeGateMean]
  | cons x A ih =>
    simp only [degreeGateMean,sub_self,zero_mul,one_mul,zero_add,ih,List.toFinset_cons]
    congr 1
    ext y
    simp only [mem_insert,mem_union]
    tauto

theorem degree_gate_slope_zero (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) :
    degreeGateSlope q A S 0=(A.map fun x=>q (insert x S)-q S).sum := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [degreeGateSlope,ih]
theorem degree_gate_curv_continuous (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) :
    Continuous (degreeGateCurv q A S) := by
  induction A generalizing S with
  | nil => exact continuous_const
  | cons x A ih =>
    have hSlope (S : Finset ι) : Continuous (degreeGateSlope q A S) :=
      continuous_iff_continuousAt.mpr (fun a=>(degree_gate_slope_hasDerivAt q A S a).continuousAt)
    exact (((continuous_const (y:=(2:ℝ))).mul ((hSlope (insert x S)).sub (hSlope S))).add
      (((continuous_const (y:=(1:ℝ))).sub continuous_id).mul (ih S))).add
      (continuous_id.mul (ih (insert x S)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
