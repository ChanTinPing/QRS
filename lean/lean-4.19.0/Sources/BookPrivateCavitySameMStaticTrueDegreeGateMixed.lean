module

public import BookPrivateCavitySameMStaticTrueDegreeGateCover
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def degreeGateDelta (x : ι) (q : Finset ι→ℝ) (S : Finset ι) : ℝ :=
  q (insert x S)-q S

theorem degree_gate_mean_delta (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) (x : ι) (a : ℝ) :
    degreeGateMean (degreeGateDelta x q) A S a =
      degreeGateMean q A (insert x S) a-degreeGateMean q A S a := by
  induction A generalizing S with
  | nil => rfl
  | cons y A ih =>
    simp only [degreeGateMean,ih]
    rw [insert_comm x y]
    ring

def degreeGateOneMarks : List ι→List (ι×List ι)
  | []=>[]
  | x::A=>(x,A)::(degreeGateOneMarks A).map (fun y=>(y.1,x::y.2))

def degreeGateTwoMarks : List ι→List (ι×ι×List ι)
  | []=>[]
  | x::A=>(degreeGateOneMarks A).map (fun y=>(x,y.1,y.2))++
    (degreeGateTwoMarks A).map (fun y=>(y.1,y.2.1,x::y.2.2))

theorem degree_gate_slope_marked (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) (a : ℝ) :
    degreeGateSlope q A S a =
      ((degreeGateOneMarks A).map fun y=>degreeGateMean (degreeGateDelta y.1 q) y.2 S a).sum := by
  induction A generalizing S with
  | nil => rfl
  | cons x A ih =>
    simp only [degreeGateSlope,degreeGateOneMarks,List.map_cons,List.map_map,List.sum_cons,Function.comp_def]
    rw [←degree_gate_mean_delta q A S x a,ih S,ih (insert x S)]
    simp only [degreeGateMean]
    have hMerge :
        (1-a)*((degreeGateOneMarks A).map fun y=>degreeGateMean (degreeGateDelta y.1 q) y.2 S a).sum+
        a*((degreeGateOneMarks A).map fun y=>degreeGateMean (degreeGateDelta y.1 q) y.2 (insert x S) a).sum =
        ((degreeGateOneMarks A).map fun y=>
          (1-a)*degreeGateMean (degreeGateDelta y.1 q) y.2 S a+
          a*degreeGateMean (degreeGateDelta y.1 q) y.2 (insert x S) a).sum := by
      induction degreeGateOneMarks A with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons]
        linarith only [ih]
    linarith only [hMerge]

theorem degree_gate_curv_marked (q : Finset ι→ℝ) (A : List ι) (S : Finset ι) (a : ℝ) :
    degreeGateCurv q A S a =
      2*((degreeGateTwoMarks A).map fun y=>
        degreeGateMean (degreeGateDelta y.1 (degreeGateDelta y.2.1 q)) y.2.2 S a).sum := by
  induction A generalizing S with
  | nil => simp [degreeGateCurv,degreeGateTwoMarks]
  | cons x A ih =>
    have hSlope : degreeGateSlope q A (insert x S) a-degreeGateSlope q A S a =
        ((degreeGateOneMarks A).map fun y=>
          degreeGateMean (degreeGateDelta x (degreeGateDelta y.1 q)) y.2 S a).sum := by
      rw [degree_gate_slope_marked,degree_gate_slope_marked]
      simp only [degree_gate_mean_delta]
      induction degreeGateOneMarks A with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons]
        linarith only [ih]
    simp only [degreeGateCurv,degreeGateTwoMarks,List.map_append,List.map_map,List.sum_append,Function.comp_def,
      degreeGateMean,hSlope,ih S,ih (insert x S)]
    have hMerge :
        (1-a)*((degreeGateTwoMarks A).map fun y=>
          degreeGateMean (degreeGateDelta y.1 (degreeGateDelta y.2.1 q)) y.2.2 S a).sum+
        a*((degreeGateTwoMarks A).map fun y=>
          degreeGateMean (degreeGateDelta y.1 (degreeGateDelta y.2.1 q)) y.2.2 (insert x S) a).sum =
        ((degreeGateTwoMarks A).map fun y=>
          (1-a)*degreeGateMean (degreeGateDelta y.1 (degreeGateDelta y.2.1 q)) y.2.2 S a+
          a*degreeGateMean (degreeGateDelta y.1 (degreeGateDelta y.2.1 q)) y.2.2 (insert x S) a).sum := by
      induction degreeGateTwoMarks A with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons,List.sum_cons]
        linarith only [ih]
    linear_combination 2*hMerge

theorem degree_gate_delta_delta (q : Finset ι→ℝ) (x y : ι) (S : Finset ι) :
    degreeGateDelta x (degreeGateDelta y q) S =
      q (insert y (insert x S))-q (insert x S)-q (insert y S)+q S := by
  unfold degreeGateDelta
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
