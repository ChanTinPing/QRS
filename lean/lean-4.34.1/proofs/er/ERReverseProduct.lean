module

public import ERReverseDensity
@[expose] public section

/-! Conditional on the physical star word, change the children's
report kernels one at a time. Every unchanged likelihood has integral
one, independent of how rarely its symbol occurs. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro
open scoped Classical

variable {A I : Type} [Fintype A] [Fintype I] (Γ : Channel A) (p : Probe.Law A)

def offer (u : I → A) (y : I → Posterior A) := ∏ j, likelihood p (u j) (y j)

theorem offer_cont (u : I → A) : Continuous (offer p u) :=
  continuous_finsetProd _ fun j _ => (likelihood_cont p _).comp (continuous_apply j)

theorem offer_nn (u : I → A) (y : I → Posterior A) : 0 ≤ offer p u y :=
  prod_nonneg fun _ _ => likelihood_nn _ _ _

theorem offer_one (cal : Calibrated Γ p) (pos : ∀ a, 0 < p.w a) (u : I → A) :
    (∫ y, offer p u y ∂(ProbabilityMeasure.pi (fun _ : I => Γ)).toMeasure) = 1 := by
  unfold offer
  rw [ProbabilityMeasure.toMeasure_pi,integral_fintype_prod_eq_prod
    (fun j : I => likelihood p (u j))]
  exact prod_eq_one fun j _ => likelihood_one cal (pos _)

def offerGap (u v : I → A) :=
  ∫ y, |offer p u y - offer p v y| ∂(ProbabilityMeasure.pi (fun _ : I => Γ)).toMeasure

theorem offer_triangle (u v w : I → A) :
    offerGap Γ p u w ≤ offerGap Γ p u v + offerGap Γ p v w := by
  let μ := (ProbabilityMeasure.pi (fun _ : I => Γ)).toMeasure
  have int (a b : I → A) : Integrable (fun y => |offer p a y - offer p b y|) μ :=
    ((offer_cont p a).sub (offer_cont p b)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold offerGap
  rw [← integral_add (int u v) (int v w)]
  exact integral_mono (int u w) ((int u v).add (int v w)) fun y => abs_sub_le _ _ _

theorem offer_slot (cal : Calibrated Γ p) (pos : ∀ a, 0 < p.w a) (u v : I → A)
    (i : I) (same : ∀ j, j ≠ i → u j = v j) :
    offerGap Γ p u v = variation Γ p (u i) (v i) := by
  let f (j : I) (q : Posterior A) :=
    if j = i then |likelihood p (u i) q - likelihood p (v i) q| else likelihood p (u j) q
  have eq (y : I → Posterior A) : |offer p u y - offer p v y| = ∏ j, f j (y j) := by
    have e : (∏ j ∈ univ.erase i, likelihood p (v j) (y j)) =
        ∏ j ∈ univ.erase i, likelihood p (u j) (y j) := by
      exact prod_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
    unfold offer
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => likelihood p (v j) (y j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => f j (y j)) (mem_univ i),e,← sub_mul,abs_mul,
      abs_of_nonneg (prod_nonneg (s:=univ.erase i)
        (f:=fun j => likelihood p (u j) (y j)) fun j _ => likelihood_nn _ _ _)]
    congr 1
    · simp [f]
    exact prod_congr rfl fun j hj => by simp [f,(mem_erase.mp hj).1]
  unfold offerGap
  simp_rw [eq]
  rw [ProbabilityMeasure.toMeasure_pi,integral_fintype_prod_eq_prod f,prod_eq_single i]
  · simp [f,variation]
  · intro j _ ne
    simp only [f,ite_eq_right ne]
    exact likelihood_one cal (pos _)
  simp

theorem offer_bound (cal : Calibrated Γ p) (pos : ∀ a, 0 < p.w a) (u v : I → A) :
    offerGap Γ p u v ≤ ∑ j, variation Γ p (u j) (v j) := by
  let a (s : Finset I) (j : I) := if j ∈ s then v j else u j
  have h (s : Finset I) : offerGap Γ p u (a s) ≤ ∑ j ∈ s, variation Γ p (u j) (v j) := by
    induction s using Finset.induction_on with
    | empty => simp [a,offerGap]
    | insert i s hi ih =>
      have same (j : I) (ne : j ≠ i) : a s j = a (insert i s) j := by simp [a,ne]
      refine (offer_triangle Γ p u (a s) (a (insert i s))).trans ?_
      rw [offer_slot Γ p cal pos _ _ i same,sum_insert hi,add_comm]
      simpa only [a,ite_eq_right hi,mem_insert_self,ite_true] using add_le_add le_rfl ih
  simpa [a] using h univ

#print axioms offer_bound
end Response.ERLower.ReportFixed
