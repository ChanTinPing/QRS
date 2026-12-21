module

public import ERReportJointContinuous
public import Response.ERLower.BayesProbe
@[expose] public section
/-! Use the common output of the physical cut/reattachment directly.
The retained observation is the first component; no external
conditional likelihood or common hidden marginal is needed. -/
open scoped Classical BigOperators Topology
open Finset Real Filter MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {O W : Type} [Fintype O] [Fintype W]

def observeJoint (J : Probe.Law (O × W)) : Probe.Law O :=
  mixedLaw J (fun a => atom a.1)

def hiddenAfter (J : Probe.Law (O × W)) (o : O) : Probe.Law W :=
  push (bayesReport J (fun a => atom a.1) o) Prod.snd

theorem ownJoint_weight (J : Probe.Law (O × W)) (o : O) (w : W) :
    (observeJoint J).w o * (hiddenAfter J o).w w = J.w (o,w) := by
  unfold hiddenAfter observeJoint
  change (mixedLaw J (fun a => atom a.1)).w o *
    (∑ a, (bayesReport J (fun a => atom a.1) o).w a * (atom a.2).w w) = _
  rw [mul_sum]
  simp_rw [← mul_assoc,bayes_report_atom]
  rw [Fintype.sum_prod_type]
  have inner (x : O) : (∑ u : W, J.w (x,u) * (atom x).w o * (atom u).w w) =
      J.w (x,w) * (atom x).w o := by
    rw [Finset.sum_eq_single w]
    · simp [atom]
    · intro u _ h
      simp [atom,h]
    · exact fun h => (h (mem_univ w)).elim
  simp_rw [inner]
  rw [Finset.sum_eq_single o]
  · simp [atom]
  · intro x _ h
    simp [atom,h]
  · exact fun h => (h (mem_univ o)).elim

theorem actualJointL1 (J K : Probe.Law (O × W)) :
    jointL1 (observeJoint J) (observeJoint K) (hiddenAfter J) (hiddenAfter K) =
      posteriorL1 J K := by
  simp only [jointL1,posteriorL1,ownJoint_weight,Fintype.sum_prod_type]

variable {A : Type} [Fintype A]

theorem empirical_read_under_actualJointL1
    {O W I : ℕ → Type} [∀ t, Fintype (O t)] [∀ t, Fintype (W t)] [∀ t, Fintype (I t)]
    (J K : ∀ t, Probe.Law (O t × W t))
    (u : ∀ t, O t → Probe.Law (I t)) (word : ∀ t, O t → I t → W t → A)
    (h : Tendsto (fun t => posteriorL1 (J t) (K t)) atTop (𝓝 0))
    (g : C(Channel A, ℝ)) {R : ℝ} (hR : 0 ≤ R) (hg : ∀ Γ, |g Γ| ≤ R) :
    Tendsto (fun t =>
      |avg (observeJoint (J t)) (fun o => g (jointChannel (u t) (hiddenAfter (J t)) (word t) o)) -
       avg (observeJoint (K t)) (fun o => g (jointChannel (u t) (hiddenAfter (K t)) (word t) o))|)
          atTop (𝓝 0) := by
  exact continuous_under_jointL1 _ _ _ _ u word (by simpa only [actualJointL1] using h) g hR hg

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.empirical_read_under_actualJointL1
