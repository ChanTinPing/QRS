module

public import BookPrivateCavitySameMStaticTrueDegreeGateSourceBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter
open scoped Classical Topology
noncomputable section

def degreeGateRegularProduct {ι : Type*} (A : Finset ι) (I : ι→ℝ→ℝ) (s : ℝ) : ℝ :=
  ∏ i∈A,(1-I i s)

def degreeGateRegularLog {ι : Type*} (A : Finset ι) (I : ι→ℝ→ℝ) (s : ℝ) : ℝ :=
  s+Real.log (degreeGateRegularProduct A I s)

theorem degree_gate_regular_log_deriv {ι : Type*} (A : Finset ι) (I : ι→ℝ→ℝ) (s : ℝ)
    (D : ι→ℝ) (hD : ∀ i∈A,HasDerivAt (I i) (D i) s) (hI : ∀ i∈A,I i s<1) :
    HasDerivAt (degreeGateRegularLog A I) (1-∑ i∈A,D i/(1-I i s)) s := by
  have hEach (i : ι) (hi : i∈A) : HasDerivAt (fun s=>Real.log (1-I i s)) (-(D i/(1-I i s))) s := by
    simpa only [neg_div] using ((hD i hi).const_sub 1).log (sub_pos.mpr (hI i hi)).ne'
  have hDel := (hasDerivAt_id s).add (HasDerivAt.sum hEach)
  simp only [sum_neg_distrib,←sub_eq_add_neg] at hDel
  have hE : ∀ᶠ t : ℝ in 𝓝 s,∀ i∈A,I i t<1 := by
    rw [eventually_all_finset A]
    exact fun i hi => (hD i hi).continuousAt.eventually (gt_mem_nhds (hI i hi))
  refine hDel.congr_of_eventuallyEq ?_
  filter_upwards [hE] with t ht
  unfold degreeGateRegularLog degreeGateRegularProduct
  rw [Real.log_prod (s:=A) (f:=fun i=>1-I i t) (fun i hi=>(sub_pos.mpr (ht i hi)).ne')]
  simp only [Pi.add_apply,id_eq,Finset.sum_apply]

theorem degree_gate_regular_parent_omission {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (I : ι→ℝ→ℝ) (s : ℝ) (p : ι) (hp : p∈A) (hI : I p s<1) :
    degreeGateRegularProduct (A.erase p) I s=degreeGateRegularProduct A I s/(1-I p s) := by
  unfold degreeGateRegularProduct
  apply (eq_div_iff (sub_pos.mpr hI).ne').mpr
  exact prod_erase_mul _ _ hp

theorem degree_gate_regular_product_log {ι : Type*} (A : Finset ι) (I : ι→ℝ→ℝ) (s : ℝ)
    (hI : ∀ i∈A,I i s<1) :
    degreeGateRegularProduct A I s=Real.exp (-(s:ℝ)+degreeGateRegularLog A I s) := by
  have hP : 0<degreeGateRegularProduct A I s := prod_pos (fun i hi=>sub_pos.mpr (hI i hi))
  rw [degreeGateRegularLog,neg_add_cancel_left,Real.exp_log hP]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
