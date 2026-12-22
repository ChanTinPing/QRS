module

public import TrueFourCycleEffectiveSignedResourceProxyTetraWinnerCylinder
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory
noncomputable section

abbrev EffectiveTetraOtherLives := (ℝ×ℝ)×(ℝ×ℝ×ℝ)

/-- The focal seed is known alive at x via its condition. Each rival's
eligibility uses its own seed life and both appropriate spokes. In the
intersection with focal eligibility, one of those spokes is already
paid; both rivals test the same remaining exterior life. -/
def effectiveTetraLiteralWinner (x y z : ℝ) : Set EffectiveTetraOtherLives :=
  {w | x<w.1.1 ∧ x<w.1.2 ∧
    ¬(y<x ∧ y<w.2.1 ∧ y<w.2.2.2 ∧ y<w.1.2) ∧
    ¬(z<x ∧ z<w.2.2.1 ∧ z<w.2.2.2 ∧ z<w.1.1)}

theorem effective_tetra_literal_winner_geometry (x y z : ℝ) :
    effectiveTetraLiteralWinner x y z =
      (Ioi x ×ˢ Ioi x) ×ˢ (effectiveTetraEarlierLeft x y∪effectiveTetraEarlierRight x z)ᶜ := by
  ext ⟨⟨a,b⟩,c,d,e⟩
  have hL : (c,d,e)∈effectiveTetraEarlierLeft x y ↔ y<x ∧ y<c ∧ y<e := by
    by_cases h : y<x <;> simp [effectiveTetraEarlierLeft,h]
  have hR : (c,d,e)∈effectiveTetraEarlierRight x z ↔ z<x ∧ z<d ∧ z<e := by
    by_cases h : z<x <;> simp [effectiveTetraEarlierRight,h]
  simp only [effectiveTetraLiteralWinner,mem_ofPred_eq,mem_prod,mem_Ioi,mem_compl_iff,
    mem_union,hL,hR]
  constructor
  · rintro ⟨ha,hb,H,J⟩
    refine ⟨⟨ha,hb⟩,?_⟩
    rintro (⟨hy,hc,he⟩|⟨hz,hd,he⟩)
    · exact H ⟨hy,hc,he,hy.trans hb⟩
    · exact J ⟨hz,hd,he,hz.trans ha⟩
  · rintro ⟨⟨ha,hb⟩,H⟩
    exact ⟨ha,hb,fun ⟨hy,hc,he,_⟩=>H (Or.inl ⟨hy,hc,he⟩),
      fun ⟨hz,hd,he,_⟩=>H (Or.inr ⟨hz,hd,he⟩)⟩

theorem effective_tetra_literal_winner_probability
    (P₁ P₂ S T P₀ : Measure ℝ)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] [IsProbabilityMeasure S]
    [IsProbabilityMeasure T] [IsProbabilityMeasure P₀]
    (x y z : ℝ) :
    (((P₁.prod P₂).prod (S.prod (T.prod P₀))).real (effectiveTetraLiteralWinner x y z)) =
     (offLifetimeTail P₁ x*offLifetimeTail P₂ x)*
       (1-(if y<x then offLifetimeTail S y*offLifetimeTail P₀ y else 0)-
          (if z<x then offLifetimeTail T z*offLifetimeTail P₀ z else 0)+
          (if y<x ∧ z<x then offLifetimeTail S y*offLifetimeTail T z*offLifetimeTail P₀ (max y z) else 0)) := by
  rw [effective_tetra_literal_winner_geometry, measureReal_prod_prod, measureReal_prod_prod,
    effective_proxy_tetra_winner_cylinder]
  rfl

#print axioms effective_tetra_literal_winner_probability
end
end JSP960.TrueFourCycle

