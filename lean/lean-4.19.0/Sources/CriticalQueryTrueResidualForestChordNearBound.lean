module

public import CriticalQueryTrueResidualForestChordAncestorMix
public import CriticalQueryTrueResidualForestChordCollision
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Relative cost of two independently sampled nonidentical endpoints
coinciding. If one side is bounded pointwise by α times the other side's
reference denominator, no division by a rare conditioning probability is
necessary. -/
theorem forest_marked_pair_diag_bound (H : Finset X) (u w : X→ℝ)
    (α : ℝ) (hu : ∀ x∈H,u x≤α) (hw : ∀ x∈H,0≤w x)
    (hw1 : ∑ x∈H,w x=1) :
    (∑ x∈H,w x*u x)≤α := by
  calc
    _ ≤ ∑ x∈H,w x*α := sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hu x hx) (hw x hx))
    _ = α := by rw [←sum_mul,hw1,one_mul]

/-- A conditional one-step adjacency check pays codegree unless the
source accidentally agrees with the prescribed adjacent label. The
exception is kept explicit, before any path-length assumption. -/
theorem forest_mark_push_adj_bad_alias [DecidableEq X] (H : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (w : X→ℝ) (K : X→X→ℝ) (a : X) (α : ℝ) (C : ℕ)
    (ha : a∈H)
    (hw0 : ∀ x∈H,0≤w x) (hw1 : ∑ x∈H,w x=1) (hα : 0≤α)
    (hK : ∀ x∈H,∀ y∈H,K x y≤α)
    (hK1 : ∀ x∈H,∑ y∈H,K x y=1)
    (hK0 : ∀ x∈H,∀ y∈H,0≤K x y)
    (hSupp : ∀ x∈H,∀ y∈H,¬G.Adj x y → K x y=0)
    (hCodeg : ∀ x∈H, x≠a → (H.filter (fun z=>G.Adj x z ∧ G.Adj a z)).card≤C) :
    (∑ x∈H,w x * ∑ y∈H.filter (G.Adj a),K x y) ≤ (C:ℝ)*α+w a := by
  have hNon : ∀ x∈H,x≠a → (∑ y∈H.filter (G.Adj a),K x y)≤(C:ℝ)*α := by
    intro x hx hxa
    have he : (∑ y∈H.filter (G.Adj a),K x y) = ∑ y∈H.filter (fun z=>G.Adj x z ∧ G.Adj a z),K x y := by
      symm
      apply sum_subset
      · intro z hz
        exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩
      · intro z hz hN
        obtain ⟨hZ,hA⟩ := mem_filter.mp hz
        exact hSupp x hx z hZ (fun h=>hN (mem_filter.mpr ⟨hZ,h,hA⟩))
    rw [he]
    exact forest_chord_two_test_conditional H G.Adj (K x) x a α (hK x hx) C (hCodeg x hx hxa) hα
  have hE : (∑ y∈H.filter (G.Adj a),K a y)≤1 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y hy _=>hK0 a ha y hy)).trans_eq (hK1 a ha)
  have hPe : ∀ x∈H, (∑ y∈H.filter (G.Adj a),K x y) ≤ (C:ℝ)*α + if x=a then 1 else 0 := by
    intro x hx
    by_cases hh : x=a
    · rw [hh,ite_eq_left rfl]
      exact hE.trans (le_add_of_nonneg_left (by positivity))
    · simpa only [ite_eq_right hh,add_zero] using hNon x hx hh
  calc
    _ ≤ ∑ x∈H,w x*((C:ℝ)*α+if x=a then 1 else 0) :=
      sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hPe x hx) (hw0 x hx))
    _ = _ := by
      simp only [mul_add,sum_add_distrib,←sum_mul,hw1,one_mul,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',ite_eq_left ha]

/-- Actual graph-walk row after the true branch tilt. The constant depends
on the uniform little branch correction, not on component size. -/
theorem forest_actual_marked_atom (H : Finset X) (G : SimpleGraph X)
    (C : X→ℝ) (a : ℝ) (ha : 0<a)
    (hd : ∀ x∈H,a≤forestHostDegree H (forestAdjMatrix G) x)
    (hC : ∀ x∈H,(3/4:ℝ)≤C x ∧ C x≤5/4)
    (x y : X) (hx : x∈H) (hy : y∈H) :
    forestTiltedKernel H (forestHostTransition H (forestAdjMatrix G)) C x y≤5/(3*a) := by
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let d := forestHostDegree H A x
  have hd' : 0<d := ha.trans_le (hd x hx)
  have hp : ∀ u∈H,∀ v∈H,0≤P u v := by
    intro u hu v hv
    apply div_nonneg _ (ha.trans_le (hd u hu)).le
    unfold A forestAdjMatrix
    split <;> norm_num
  have hp1 : ∀ u∈H, ∑ v∈H,P u v=1 :=
    fun u hu=>forest_host_transition_sum H A u (ha.trans_le (hd u hu)).ne'
  let Z := forestKernelApply H P C x
  have hZ : 3/4≤Z := by
    have h := sum_le_sum (s:=H) (fun v hv=>mul_le_mul_of_nonneg_left (hC v hv).1 (hp x hx v hv))
    rw [←sum_mul,hp1 x hx,one_mul] at h
    exact h
  have hZ0 : 0<Z := by linarith
  have hA : A x y≤1 := by
    unfold A forestAdjMatrix
    split <;> norm_num
  have hP : P x y≤1/a := by
    change A x y/d≤1/a
    exact div_le_div_of_nonneg_right hA hd'.le |>.trans (one_div_le_one_div_of_le ha (hd x hx))
  change (P x y*C y)/Z ≤ _
  have he := mul_le_mul hP (hC y hy).2 (by linarith [(hC y hy).1] : 0≤C y)
    (by positivity : 0≤1/a)
  refine (div_le_div_of_nonneg_right he hZ0.le).trans ?_
  refine (div_le_div_of_nonneg_left (by positivity : 0≤(1/a)*(5/4)) (by norm_num : (0:ℝ)<3/4) hZ).trans_eq ?_
  ring

end
end JSP960.CriticalQuery.FixedSample

