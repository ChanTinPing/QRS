module

public import TrueFourCycleIndependentOffThickSquareFrobenius
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.TerminalDegreeAdaptive JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offThickPhysicalDirections (N : ℕ) (G : Graph) (u : Fin N) : Finset (Fin N) :=
  univ.filter (fun v=>prefixAdjacency G u v=1)

/-- The true undirected physical gradient sum embeds into directed
occupied slots; no doubling is required for this upper bound. -/
theorem off_thick_physical_gradient_readout
    (N i : ℕ) (G : Graph) (base : Offer) (hG : ∀ e∈G,e.1<e.2 ∧ e.2<N) :
    let Q := degreeGateModelQ (sharedBFLD N i) 1
    let W := offThickNominalMatrix N i G base
    (∑ e∈G.toFinset,|ordinaryPhysicalGradient N base (nativeDegreeScale N/(N:ℝ)) G e|) ≤
      ∑ u,∑ v∈offThickPhysicalDirections N G u,|signedGradient (fun a b=>Q*W a b) v u| := by
  intro Q W
  have hQ : 0<Q := by unfold Q degreeGateModelQ; positivity
  have hMat : (fun a b=>Q*W a b)=
      signedCenter (nativePrefixGradientField N G base) (nativeDegreeScale N/(N:ℝ)) := by
    funext a b
    by_cases h : a=b
    · simp [W,offThickNominalMatrix,signedCenter,nativePrefixGradientField,h]
    · change Q*(nativePrefixGradientField N G base a b/Q-(nativeDegreeScale N/(N:ℝ)/Q-
          if a=b then nativeDegreeScale N/(N:ℝ)/Q else 0)) =
        nativePrefixGradientField N G base a b-(nativeDegreeScale N/(N:ℝ)-
          if a=b then nativeDegreeScale N/(N:ℝ) else 0)
      rw [ite_eq_right h,ite_eq_right h,sub_zero,sub_zero,←sub_div,mul_div_cancel₀ _ hQ.ne']
  let S := (univ : Finset (Fin N)).sigma (offThickPhysicalDirections N G)
  let g (q : Σ _ : Fin N,Fin N) :=
    |signedGradient (fun a b=>Q*W a b) q.2 q.1|
  let f (e : {e // e∈G.toFinset}) : Σ _ : Fin N,Fin N :=
    let h := hG e.val (List.mem_toFinset.mp e.property)
    ⟨⟨e.val.2,h.2⟩,⟨e.val.1,h.1.trans h.2⟩⟩
  have hf : Function.Injective f := by
    intro e e' h
    apply Subtype.ext
    have h2 := congrArg (fun q : Σ _ : Fin N,Fin N=>q.1.val) h
    have h1 := congrArg (fun q : Σ _ : Fin N,Fin N=>q.2.val) h
    exact Prod.ext h1 h2
  have hS : G.toFinset.attach.map ⟨f,hf⟩⊆S := by
    intro q hq
    obtain ⟨e,_,rfl⟩ := mem_map.mp hq
    apply mem_sigma.mpr
    refine ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have he := hG e.val (List.mem_toFinset.mp e.property)
    have hC : canonicalEdge e.val.2 e.val.1=e.val := by
      exact Prod.ext (min_eq_right he.1.le) (max_eq_left he.1.le)
    have hNe : (f e).1≠(f e).2 := fun heq=>he.1.ne (congrArg Fin.val heq).symm
    exact ite_eq_left ⟨hNe,by change canonicalEdge e.val.2 e.val.1∈G; rw [hC]; exact List.mem_toFinset.mp e.property⟩
  have hAlias (e : {e // e∈G.toFinset}) :
      |ordinaryPhysicalGradient N base (nativeDegreeScale N/(N:ℝ)) G e.val|=g (f e) := by
    unfold g
    rw [hMat]
    have he := hG e.val (List.mem_toFinset.mp e.property)
    have hE : canonicalEdge (f e).2.val (f e).1.val=e.val :=
      Prod.ext (min_eq_left he.1.le) (max_eq_right he.1.le)
    have hGrad := ordinary_physical_gradient_entry N base (nativeDegreeScale N/(N:ℝ)) G (f e).2 (f e).1
    rw [hE] at hGrad
    exact congrArg abs hGrad
  rw [←Finset.sum_attach]
  calc
    _ = ∑ e∈G.toFinset.attach,g (f e) := Finset.sum_congr rfl (fun e _=>hAlias e)
    _ = ∑ q∈G.toFinset.attach.map ⟨f,hf⟩,g q := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ q∈S,g q := Finset.sum_le_sum_of_subset_of_nonneg hS (fun q _ _=>abs_nonneg _)
    _ = _ := by unfold S g; rw [Finset.sum_sigma]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
