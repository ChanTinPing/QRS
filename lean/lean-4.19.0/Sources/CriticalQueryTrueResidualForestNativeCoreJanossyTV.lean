module

public import CriticalQueryTrueResidualForestNativeCorePlantedFIFO
public import CriticalQueryPredictableHellinger
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
open scoped Classical
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem eventTV_of_lower_likelihood_on_plant (P Q : FiniteLaw A) (good : A→Prop)
    (e : ℝ) (he : 0≤e)
    (h : ∀ a,good a→(1-e)*Q.mass a≤P.mass a) :
    EventTVBound P.mass Q.mass (e+failMass Q good) := by
  classical
  have ht (s : Finset A) : (∑ a∈s,Q.mass a)-(∑ a∈s,P.mass a)≤e+failMass Q good := by
    rw [←sum_sub_distrib,←sum_filter_add_sum_filter_not (s:=s) good]
    have h1 : (∑ a∈s.filter good,(Q.mass a-P.mass a))≤e := by
      calc
        _ ≤ ∑ a∈s.filter good,e*Q.mass a := by
          apply sum_le_sum
          intro a ha
          have hL := h a ((mem_filter.mp ha).2)
          linarith only [hL]
        _ = e*(∑ a∈s.filter good,Q.mass a) := by rw [mul_sum]
        _ ≤ e := by
          have hp := (sum_le_sum_of_subset_of_nonneg (subset_univ (s.filter good))
            (fun a _ _=>Q.nonneg a)).trans_eq Q.total
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hp he
    have h2 : (∑ a∈s.filter (fun a=>¬good a),(Q.mass a-P.mass a))≤failMass Q good := by
      unfold failMass
      refine (sum_le_sum (fun a _=>sub_le_self _ (P.nonneg a))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ s))
        (fun a _ _=>Q.nonneg a)
    exact add_le_add h1 h2
  intro s
  have hcom (M : FiniteLaw A) :
      (∑ a∈sᶜ,M.mass a)=1-(∑ a∈s,M.mass a) := by
    have H := sum_filter_add_sum_filter_not (s:=(univ:Finset A)) (fun a=>a∈s) M.mass
    rw [M.total] at H
    have h0 : ((univ : Finset A).filter fun a=>a∈s)=s := by ext a; simp
    have h1 : ((univ : Finset A).filter fun a=>a∉s)=sᶜ := by ext a; simp
    rw [h0,h1] at H
    linarith only [H]
  have H := ht sᶜ
  rw [hcom P,hcom Q] at H
  exact abs_le.mpr ⟨by linarith only [ht s],by linarith only [H]⟩

#print axioms eventTV_of_lower_likelihood_on_plant
end
end JSP960.CriticalQuery.Predictable
