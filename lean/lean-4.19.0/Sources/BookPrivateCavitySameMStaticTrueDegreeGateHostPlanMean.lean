module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanPaid
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkPlan
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

def degreeGatePaidPrefixRoster {N s : ℕ} (P : ℕ→Option (ℕ×Bool)) (x : Edge)
    (G : Graph) : Finset (Fin (s+2) → Fin N) := Finset.univ.filter fun f =>
    Function.Injective f ∧
    canonicalEdge (degreeAuxFill f 0) (degreeAuxFill f 1)∈G ∧
    canonicalEdge (degreeAuxFill f x.1) (degreeAuxFill f x.2)∈G ∧
    ∀ z∈degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill f) (0,1)) P
      ((List.range' 2 s).map (degreeAuxFill f)),
      canonicalEdge z.1.1 z.2∈G ∧ canonicalEdge z.1.2 z.2∈G

theorem degree_gate_paid_prefix_count_le {N s : ℕ} (P : ℕ→Option (ℕ×Bool)) (x : Edge) (G : Graph) :
    ((degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card:ℝ) ≤
      degreeAuxTemplateCount (univ.filter Function.Injective)
        (degreeAuxPhysicalMotif (N:=N) (v:=s+1) (insert x (degreeGateSlotTemplate (degreeGateSymbolicParents P s)))) G := by
  classical
  let R := degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G
  let A : Finset (Fin (s+2)→Fin N) := univ.filter Function.Injective
  let F := degreeAuxPhysicalMotif (N:=N) (v:=s+1) (insert x (degreeGateSlotTemplate (degreeGateSymbolicParents P s)))
  have hSub : R ⊆ A := fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.1⟩
  have hPay (f : Fin (s+2)→Fin N) (hf : f∈R) : degreeAuxSeedPay (F f) G = 1 := by
    obtain ⟨_,_,hRoot,hX,hL⟩ := mem_filter.mp hf
    exact ite_eq_left (degree_gate_symbolic_paid_embed P f x G hRoot hX hL)
  change (R.card:ℝ) ≤ ∑ f∈A,degreeAuxSeedPay (F f) G
  rw [←show (∑ _f∈R,(1:ℝ))=(R.card:ℝ) by simp]
  calc
    _ = ∑ f∈R,degreeAuxSeedPay (F f) G := sum_congr rfl (fun f hf=> (hPay f hf).symm)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hSub (fun f _ _=>by
      unfold degreeAuxSeedPay
      split_ifs <;> norm_num)

theorem degree_gate_host_actual_plan_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ s : ℕ,∀ P : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤ (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_paid_template_mean hc hca hcw hcm K] with N hM
  intro h hh s P x hx hX hAbsent hSize p
  have H := degree_gate_symbolic_parents P s
  refine (guardedHostMean_mono _ _ _ _ (degree_gate_paid_prefix_count_le P x) _ _ _).trans
    (hM h hh s (degreeGateSymbolicParents P s) (fun i=>(H i).1) (fun i=>(H i).2) x hx hX hAbsent hSize)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
