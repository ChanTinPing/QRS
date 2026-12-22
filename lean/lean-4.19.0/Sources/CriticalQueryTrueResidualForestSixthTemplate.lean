module

public import CriticalQueryTrueResidualForestSixthPatternEquiv
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def sixWalkOK (G : SimpleGraph X) (a : SixWalkTuple X) : Prop :=
  ∀ i,G.Adj (sixWalkRoles a i) (sixWalkRoles a (i+1))

def sixTemplateOK (G : SimpleGraph X) (c : Fin 6→Fin 6) (g : SixPatternVertex c→X) : Prop :=
  ∀ i,G.Adj (g (sixPatternAt c i)) (g (sixPatternAt c (i+1)))

theorem sixWalkWeight_adj (G : SimpleGraph X) (a : SixWalkTuple X) [Decidable (sixWalkOK G a)] :
    sixWalkWeight (forestAdjMatrix G) a = if sixWalkOK G a then 1 else 0 := by
  classical
  rw [sixWalkWeight_eq_product]
  by_cases h : sixWalkOK G a
  · simp [forestAdjMatrix,h,ite_eq_left (h _)]
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, ¬G.Adj (sixWalkRoles a i) (sixWalkRoles a (i+1)) := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (by simp [forestAdjMatrix,hi])

def sixPatternGraph (c : Fin 6→Fin 6) : SimpleGraph (SixPatternVertex c) where
  Adj i j := i≠j ∧ (min i.val j.val,max i.val j.val)∈sixPatternEdges c
  symm := ⟨fun i j h => ⟨h.1.symm,by rw [min_comm,max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem six_pattern_edges_expected (c : Fin 6→Fin 6) (hL : ∀ i,c i≠c (i+1))
    (G : SimpleGraph X) (g : SixPatternVertex c→X) :
    sixTemplateOK G c g ↔ ∀ x y,(sixPatternGraph c).Adj x y → G.Adj (g x) (g y) := by
  constructor
  · intro hs x y he
    obtain ⟨i,hi,hEq⟩ := mem_image.mp he.2
    have hf : (min (c i) (c (i+1)),max (c i) (c (i+1)))=(min x.val y.val,max x.val y.val) := hEq
    by_cases hxy : x.val≤y.val
    · rw [min_eq_left hxy,max_eq_right hxy] at hf
      by_cases hiC : c i≤c (i+1)
      · rw [min_eq_left hiC,max_eq_right hiC] at hf
        have h1 : sixPatternAt c i=x := Subtype.ext (congrArg Prod.fst hf)
        have h2 : sixPatternAt c (i+1)=y := Subtype.ext (congrArg Prod.snd hf)
        simpa only [h1,h2] using hs i
      · have hc : c (i+1)≤c i := le_of_not_ge hiC
        rw [min_eq_right hc,max_eq_left hc] at hf
        have h1 : sixPatternAt c i=y := Subtype.ext (congrArg Prod.snd hf)
        have h2 : sixPatternAt c (i+1)=x := Subtype.ext (congrArg Prod.fst hf)
        simpa only [h1,h2] using (hs i).symm
    · have hxy' : y.val≤x.val := le_of_not_ge hxy
      rw [min_eq_right hxy',max_eq_left hxy'] at hf
      by_cases hiC : c i≤c (i+1)
      · rw [min_eq_left hiC,max_eq_right hiC] at hf
        have h1 : sixPatternAt c i=y := Subtype.ext (congrArg Prod.fst hf)
        have h2 : sixPatternAt c (i+1)=x := Subtype.ext (congrArg Prod.snd hf)
        simpa only [h1,h2] using (hs i).symm
      · have hc : c (i+1)≤c i := le_of_not_ge hiC
        rw [min_eq_right hc,max_eq_left hc] at hf
        have h1 : sixPatternAt c i=x := Subtype.ext (congrArg Prod.snd hf)
        have h2 : sixPatternAt c (i+1)=y := Subtype.ext (congrArg Prod.fst hf)
        simpa only [h1,h2] using hs i
  · intro hs i
    apply hs (sixPatternAt c i) (sixPatternAt c (i+1))
    exact ⟨fun h=>hL i (congrArg Subtype.val h),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩

theorem six_pattern_embedding_preserves_actual (H : Finset X) (G : SimpleGraph X)
    (c : Fin 6→Fin 6) (hmin : ∀ i,c i ≤ i) (hid : ∀ i,c (c i)=c i)
    (a : SixPatternAssign H c) :
    sixWalkOK G a.val ↔ sixTemplateOK G c (sixPatternEmbeddingEquiv H c hmin hid a).val := by
  have he : ∀ i,sixWalkRoles a.val (c i)=sixWalkRoles a.val i := by
    intro i
    rw [←congrFun a.property.2 i]
    exact sixCanon_value _ _
  unfold sixWalkOK sixTemplateOK
  change (∀ i,G.Adj (sixWalkRoles a.val i) (sixWalkRoles a.val (i+1))) ↔
    ∀ i,G.Adj (sixWalkRoles a.val (c i)) (sixWalkRoles a.val (c (i+1)))
  simp only [he]

end
end JSP960.CriticalQuery.FixedSample
