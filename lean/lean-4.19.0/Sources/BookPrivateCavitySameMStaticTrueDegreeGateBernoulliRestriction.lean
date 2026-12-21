module

public import BookPrivateCavitySameMStaticTrueDegreeGateInitialCompare
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [DecidableEq ι]

theorem degree_gate_mean_perm (q : Finset ι→ℝ) {A B : List ι}
    (h : A.Perm B) (S : Finset ι) (a : ℝ) :
    degreeGateMean q A S a=degreeGateMean q B S a := by
  induction h generalizing S with
  | nil => rfl
  | cons x h ih => simp only [degreeGateMean,ih]
  | swap x y A =>
    simp only [degreeGateMean]
    rw [Finset.insert_comm x y]
    ring
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ S).trans (ih₂ S)

theorem degree_gate_mean_restrict (q : Finset ι→ℝ) (A : List ι) (S U : Finset ι) (a : ℝ) :
    degreeGateMean (fun B=>q (B∩U)) A S a =
      degreeGateMean q (A.filter fun t=>decide (t∈U)) (S∩U) a := by
  induction A generalizing S with
  | nil => rfl
  | cons t A ih =>
    simp only [degreeGateMean,ih,List.filter_cons]
    by_cases h : t∈U
    · have hI : insert t S∩U=insert t (S∩U) := by
        ext j
        by_cases hj : j=t <;> simp [hj,h]
      simp [h,hI,degreeGateMean]
    · have hI : insert t S∩U=S∩U := by
        ext j
        by_cases hj : j=t <;> simp [hj,h]
      simp only [h,decide_false,Bool.false_eq_true,if_false,hI]
      ring

theorem degree_gate_mean_add_const (q : Finset ι→ℝ) (C : ℝ) (A : List ι) (S : Finset ι) (a : ℝ) :
    degreeGateMean (fun B=>q B+C) A S a=degreeGateMean q A S a+C := by
  induction A generalizing S with
  | nil => rfl
  | cons t A ih => simp only [degreeGateMean,ih]; ring

theorem degree_gate_mean_mono_support (q r : Finset ι→ℝ) (A : List ι) (S : Finset ι)
    (a : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (h : ∀ B⊆S∪A.toFinset,q B≤r B) :
    degreeGateMean q A S a≤degreeGateMean r A S a := by
  induction A generalizing S with
  | nil => exact h S (subset_union_left)
  | cons t A ih =>
    simp only [degreeGateMean]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha1)
      exact ih S (fun B hB=>h B (hB.trans (by
        intro j hj; simp only [List.toFinset_cons,mem_union,mem_insert] at *; tauto)))
    · apply mul_le_mul_of_nonneg_left _ ha
      exact ih (insert t S) (fun B hB=>h B (hB.trans (by
        intro j hj; simp only [List.toFinset_cons,mem_union,mem_insert] at *; tauto)))

theorem degree_gate_mean_abs_support (q r : Finset ι→ℝ) (A : List ι) (S : Finset ι)
    (a ε : ℝ) (ha : 0≤a) (ha1 : a≤1)
    (h : ∀ B⊆S∪A.toFinset,|q B-r B|≤ε) :
    |degreeGateMean q A S a-degreeGateMean r A S a|≤ε := by
  apply abs_le.mpr
  have hp := degree_gate_mean_mono_support q (fun B=>r B+ε) A S a ha ha1
    (fun B hB=>by change q B≤r B+ε; have hh := (abs_le.mp (h B hB)).2; linarith)
  have hm := degree_gate_mean_mono_support r (fun B=>q B+ε) A S a ha ha1
    (fun B hB=>by change r B≤q B+ε; have hh := (abs_le.mp (h B hB)).1; linarith)
  rw [degree_gate_mean_add_const] at hp hm
  constructor <;> linarith only [hp,hm]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
