module

public import BookPrivateCavitySameMStaticTrueDegreeGateConeMass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical ENNReal
noncomputable section

def degreeGateIndependentSubTape {I P J : Type*} {B : J → Type*}
    (g : P → I) (b : (j : J) → B j → I) (x : I → ℝ) :
    (P→ℝ) × ((j : J)→B j→ℝ) :=
  (fun i=>x (g i),fun j i=>x (b j i))

theorem degree_gate_independent_subtape {I P J : Type*} {B : J → Type*}
    [Fintype I] [Fintype P] [Fintype J] [∀ j,Fintype (B j)]
    (g : P → I) (b : (j : J) → B j → I)
    (hg : Function.Injective g) (hb : Function.Injective (fun i : Σ j,B j=>b i.1 i.2))
    (hsep : ∀ (q : P) (j : J) (i : B j),g q≠b j i)
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] :
    MeasurePreserving (degreeGateIndependentSubTape g b) (Measure.pi μ)
      ((Measure.pi fun q=>μ (g q)).prod (Measure.pi fun j=>Measure.pi fun i=>μ (b j i))) := by
  let f : P ⊕ (Σ j,B j) → I := Sum.elim g (fun i=>b i.1 i.2)
  have hf : Function.Injective f := by
    rintro (a|a) (c|c) h
    · exact congrArg Sum.inl (hg h)
    · exact False.elim (hsep a c.1 c.2 h)
    · exact False.elim (hsep c a.1 a.2 h.symm)
    · exact congrArg Sum.inr (hb h)
  have h1 := degree_gate_subtape_preserving f hf μ
  have h2 := measurePreserving_sumPiEquivProdPi (X:=fun _ : P ⊕ (Σ j,B j)=>ℝ) (fun i=>μ (f i))
  let F (x : (Σ j,B j)→ℝ) (j : J) (i : B j) : ℝ := x ⟨j,i⟩
  have h3 : MeasurePreserving F (Measure.pi fun i : (Σ j,B j)=>μ (b i.1 i.2))
      (Measure.pi fun j=>Measure.pi fun i=>μ (b j i)) := by
    have hF : Measurable F := measurable_pi_lambda _ (fun j=>
      measurable_pi_lambda _ (fun i=>measurable_pi_apply (⟨j,i⟩ : Σ j,B j)))
    let D (y : (j : J)→B j→ℝ) (i : Σ j,B j) := y i.1 i.2
    have hD : Measurable D := measurable_pi_lambda _ (fun i=>
      (measurable_pi_apply i.2).comp (measurable_pi_apply i.1))
    let E : ((Σ j,B j)→ℝ) ≃ᵐ ((j : J)→B j→ℝ) :=
      ⟨⟨F,D,by intro x; rfl,by intro y; rfl⟩,hF,hD⟩
    have hReverse : MeasurePreserving E.symm
        (Measure.pi fun j=>Measure.pi fun i=>μ (b j i))
        (Measure.pi fun i : (Σ j,B j)=>μ (b i.1 i.2)) := by
      refine ⟨E.symm.measurable,(Measure.pi_eq (fun s hs=>?_)).symm⟩
      rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hs)]
      have hi : E.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi
          (fun j=>Set.univ.pi (fun i : B j=>s ⟨j,i⟩)) := by
        ext y
        simp only [Set.mem_preimage,Set.mem_univ_pi]
        change (∀ i : Σ j,B j,y i.1 i.2∈s i) ↔ ∀ j i,y j i∈s ⟨j,i⟩
        exact ⟨fun H j i=>H ⟨j,i⟩,fun H i=>H i.1 i.2⟩
      rw [hi,Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      rw [Fintype.prod_sigma]
    exact hReverse.symm E.symm
  have ht := ((MeasurePreserving.id (Measure.pi fun q=>μ (g q))).prod h3).comp (h2.comp h1)
  exact ht

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
