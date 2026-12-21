module

public import SATReverseOwnerCost
public import Response.SATGraph.Occupancy
@[expose] public section

/-! A perspective of a product experiment reads just the chosen
owner. Zero likelihoods for an unrelated owner annihilate the payout;
no posterior condition on null events is needed. -/
noncomputable section
open scoped Classical
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.ReverseReport
variable {I X A : Type} [Fintype I] [Fintype X] [Fintype A]

theorem project_iid [DecidableEq I] (μ : Probe.Law X) (h : I → X → ℝ)
    (i : I) (g : X → A) (f : UnitTest A) :
    f.project (iid μ I) (fun z => g (z i)) (fun z => ∏ j, h j (z j)) =
      f.project μ g (h i) * ∏ j ∈ univ.erase i, avg μ (h j) := by
  let t := ∏ j ∈ univ.erase i, avg μ (h j)
  have e (b : X → ℝ) :
      avg (iid μ I) (fun z => (∏ j, h j (z j)) * b (z i)) =
        avg μ (fun x => h i x * b x) * t := by
    let r := fun (j : I) (x : X) => h j x * (if i=j then b x else 1)
    have hr (z : I → X) : (∏ j, h j (z j)) * b (z i) = ∏ j, r j (z j) := by
      simp only [r,prod_mul_distrib]
      simp
    simp_rw [hr]
    rw [avg_prod_iid μ r,← mul_prod_erase _ _ (mem_univ i)]
    apply congrArg₂ (· * ·)
    · simp [r]
    · refine prod_congr rfl fun j hj => ?_
      simp only [r,ite_eq_right (Ne.symm (mem_erase.mp hj).1),mul_one]
  have en := e (fun _ => 1)
  simp only [mul_one] at en
  rw [UnitTest.project,UnitTest.project,en]
  have eh (j : A) := e (fun x => (atom (g x)).w j)
  simp_rw [eh]
  by_cases ht : t = 0
  · change _ = _ * t
    simp [ht]
  · simp only [mul_div_mul_right _ _ ht]
    exact mul_right_comm _ _ _

theorem project_cell {U : Type} [Fintype U] [Subsingleton U]
    (μ : Probe.Law X) (a : X → U) (y : Seen μ a)
    (f : UnitTest A) (g : X → A) (h : X → ℝ) :
    f.project (inCell μ a y) (fun z => g z.val) (fun z => h z.val) =
      f.project μ g h := by
  have hc (r : X → ℝ) : avg (inCell μ a y) (fun z => r z.val) = avg μ r := by
    have hq := cell_avg μ a r
    have hy (w : Seen μ a) : avg (inCell μ a w) (fun z => r z.val) =
        avg (inCell μ a y) (fun z => r z.val) := by rw [Subsingleton.elim w y]
    simpa only [hy,avg_const] using hq
  rw [UnitTest.project,UnitTest.project,hc]
  apply congrArg (_ * ·)
  apply congrArg f.val
  funext j
  rw [hc (fun x => h x * (atom (g x)).w j)]

#print axioms project_iid
#print axioms project_cell

end Response.SATModel.ReverseReport
open Response.SATGraph.Slate Response.SATGraph.Bipartite.Stage
namespace Response.SATModel.ReverseReport
set_option maxHeartbeats 500000

section Drop
variable {I J X : Type} [Fintype I] [Fintype J] [MeasurableSpace X]
    (e : (I ⊕ Unit) ≃ J) (μ : J → Measure X) [∀ j, IsProbabilityMeasure (μ j)]

theorem drop_integral {g : (I → X) → ℝ} (hg : Measurable g) :
    (∫ y, g y ∂Measure.pi (fun i => μ (e (.inl i)))) =
      ∫ y, g (fun i => y (e (.inl i))) ∂Measure.pi μ := by
  let d := fun (y : J → X) (i : I) => y (e (.inl i))
  have md : Measurable d := Measurable.of_eval fun i => measurable_pi_apply _
  have h : Measure.pi (fun i => μ (e (.inl i))) = (Measure.pi μ).map d := by
    apply Measure.pi_eq
    intro s hs
    let t : J → Set X := (Sum.elim s (fun _ => Set.univ)) ∘ e.symm
    have he : d ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
      ext y
      simp only [Set.mem_preimage,Set.mem_univ_pi]
      constructor
      · intro h j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i => simpa only [t,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using h i
        | inr u => simp [t]
      · intro h i
        simpa only [d,t,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl] using h (e (.inl i))
    rw [Measure.map_apply md (MeasurableSet.univ_pi hs),he,Measure.pi_pi,
      ← Equiv.prod_comp e (fun j => μ j (t j)),Fintype.prod_sum_type]
    simp [t]
  rw [h,integral_map md.aemeasurable hg.aestronglyMeasurable]

end Drop

variable {A X D : Type} [Fintype A] [Fintype X] [Fintype D] [Subsingleton D]
  {b : ℕ} [NeZero b] (M : Slate.Garden A X D b) (a : Slate.At b)

def portColour (z : X) (j : Slate.At b) := if j.2 then M.right z j.1 else M.left z j.1

def allReports (v : ReportLaw A) (j : Slate.At b) : Measure (SimplexRow A) := v (!j.2)

instance allReports_prob (v : ReportLaw A) (j : Slate.At b) :
    IsProbabilityMeasure (allReports v j) := by unfold allReports; infer_instance

def tipEquiv (a : Slate.At b) :=
  (Slate.puncture b a).trans (Slate.layout b).symm

theorem tip_end : tipEquiv a (Sum.inr ()) = a := by simp [tipEquiv,puncture_tip]

theorem tip_ne (i : Fin (b+b-1)) : tipEquiv a (.inl i) ≠ a := by
  intro h
  exact Sum.inl_ne_inr (tipEquiv a |>.injective (h.trans (tip_end a).symm))

def excludeWeight (y : Slate.At b → SimplexRow A) (z : X) :=
  ∏ j, if j = a then (1:ℝ) else (y j).val (portColour M z j) / M.p.w (portColour M z j)

def fullPayout (f : UnitTest A) (y : Slate.At b → SimplexRow A) :=
  f.project M.q (fun z => portColour M z a) (excludeWeight M a y)

omit [Fintype D] [Subsingleton D] in
theorem cofactor (y : Slate.At b → SimplexRow A) (z : X) :
    excludeWeight M a y z =
      (∏ i : Fin (b+b-1), M.p.w (portColour M z (tipEquiv a (.inl i))))⁻¹ *
      (∏ i : Fin (b+b-1), (y (tipEquiv a (.inl i))).val (portColour M z (tipEquiv a (.inl i)))) := by
  unfold excludeWeight
  rw [← Equiv.prod_comp (tipEquiv a) (fun j => if j = a then (1:ℝ) else
    (y j).val (portColour M z j) / M.p.w (portColour M z j)),Fintype.prod_sum_type]
  simp only [ite_eq_right (tip_ne a _), Fintype.prod_unique, show (default:Unit) = () from rfl,
    tip_end, ite_true, mul_one, prod_div_distrib]
  rw [div_eq_mul_inv,mul_comm]

theorem tip_project (d : Slate.Garden.Color M) (f : UnitTest A)
    (y : Slate.At b → SimplexRow A) :
    (addPacket (M.requests a) d).weighted M.p (Slate.Garden.answerAt a d) f
      (fun i => y (tipEquiv a (.inl i))) = fullPayout M a f y := by
  rw [fullPayout, ← project_cell M.q M.tag d]
  have hg : Slate.Garden.answerAt a d = (fun z => portColour M z.val a) := by
    funext z
    rw [Slate.Garden.answerAt, Slate.Garden.tip_eq]
    rfl
  rw [hg]
  rw [show excludeWeight M a y = _ from funext (cofactor M a y)]
  rfl

theorem fullPayout_meas (d : Slate.Garden.Color M) (f : UnitTest A) :
    Measurable (fullPayout M a f) := by
  have hd : Measurable (fun y : Slate.At b → SimplexRow A => fun i => y (tipEquiv a (.inl i))) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have h := ((addPacket (M.requests a) d).weighted_continuous M.p
    (Slate.Garden.answerAt a d) f M.hp).measurable.comp hd
  simp only [Function.comp_def,tip_project] at h
  exact h

theorem weak_as_full (d : Slate.Garden.Color M) (f : UnitTest A) (v : ReportLaw A) :
    (addPacket (M.requests a) d).weakPrediction M.p (M.order a)
      (Slate.Garden.answerAt a d) f v =
    ∫ y, fullPayout M a f y ∂Measure.pi (allReports v) := by
  have h := drop_integral (tipEquiv a) (allReports (b:=b) v)
    ((addPacket (M.requests a) d).weighted_continuous M.p
      (Slate.Garden.answerAt a d) f M.hp).measurable
  simp only [tip_project] at h
  exact h

#print axioms weak_as_full
end Response.SATModel.ReverseReport
