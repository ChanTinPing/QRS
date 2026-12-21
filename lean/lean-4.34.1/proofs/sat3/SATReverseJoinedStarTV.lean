module

public import SATReverseStarCosts
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem FullReader.joined_cost (E : FullReader Γ) (K : HalfReader d)
    (l l' : Fin m → LiteralEdgeReport d) (r r' : Fin n → LiteralEdgeReport d) (i : Fin (m+n))
    (A : Fin m → ℝ≥0∞) (B : Fin n → ℝ≥0∞)
    (hl : ∀ j : Fin m,Fin.castAdd n j≠i →
      localTV (K true (false,l j)) (K true (false,l' j)) ≤ A j)
    (hr : ∀ j : Fin n,Fin.natAdd m j≠i →
      localTV (K true (true,r j)) (K true (true,r' j)) ≤ B j) :
    ENNReal.ofReal (jointEventTV
      (E.childRead K false ⟨joinSignedWords ⟨m,l⟩ ⟨n,r⟩,i⟩)
      (E.childRead K false ⟨joinSignedWords ⟨m,l'⟩ ⟨n,r'⟩,i⟩)) ≤
        (∑ j,A j) + ∑ j,B j := by
  let C : Fin (m+n) → ℝ≥0∞ := Fin.addCases A B
  have hC : (∑ j,C j) = (∑ j,A j) + ∑ j,B j := by
    rw [Fin.sum_univ_add]
    simp only [C,Fin.addCases_left,Fin.addCases_right]
  rw [← hC]
  refine E.paired_word K false i (joinSignedWords ⟨m,l⟩ ⟨n,r⟩).2
    (joinSignedWords ⟨m,l'⟩ ⟨n,r'⟩).2 ?_ C ?_
  · funext j
    refine Fin.addCases ?_ ?_ j <;> intro k <;>
      simp only [publicSigns,joinSignedWords,Fin.addCases_left,Fin.addCases_right]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k hk
      simp only [C,joinSignedWords,Fin.addCases_left]
      exact hl k hk
    · intro k hk
      simp only [C,joinSignedWords,Fin.addCases_right]
      exact hr k hk

theorem FullReader.variable_leaf (E : FullReader Γ) (K : HalfReader d)
    (u : Bool) (x : Fin m → ClausePanel d) (y : Fin n → ClausePanel d) (hy : clears y)
    (i : Fin (m+1)) (c c' : ClausePanel d) (h : c.2=false) (h' : c'.2=true) :
    ENNReal.ofReal (jointEventTV
      (E.childRead (canonical K) false (readPanelAt d u c (flatPanel x y) i.val))
      (E.childRead (canonical K) false (readPanelAt d u c' (flatPanel x y) i.val))) ≤
        ∑ j, priceAt K x y j := by
  let L := fun t : ClausePanel d => fun j : Fin n => armResult false (insertArray x i t) y j.val
  let R := fun t : ClausePanel d => fun j : Fin (m+1) => armResult true (insertArray x i t) y j.val
  have ho : ∀ (v : Bool) (j : Fin (m+1)),j≠i →
      localTV (canonical K true (v,R c j)) (canonical K true (v,R c' j)) ≤ 0 := by
    intro v j hj
    simp only [R,own_read _ _ _ _ hy j,insertArray_other x i c c' j hj,localTV_refl,le_refl]
  rw [readPanelAt_eq _ _ _ i, readPanelAt_eq _ _ _ i]
  cases u
  · have he := E.joined_cost (canonical K) (R c) (R c') (L c) (L c')
      (Fin.castAdd n i) (fun _=>0) (priceAt K x y)
      (fun j hj=>ho false j (fun e=>hj (congrArg (Fin.castAdd n) e)))
      (fun j _=>priceAt_bound K true x y hy j i c c' h h')
    rw [Finset.sum_const_zero,zero_add] at he
    exact he
  · have he := E.joined_cost (canonical K) (L c) (L c') (R c) (R c')
      (Fin.natAdd n i) (priceAt K x y) (fun _=>0)
      (fun j _=>priceAt_bound K false x y hy j i c c' h h')
      (fun j hj=>ho true j (fun e=>hj (congrArg (Fin.natAdd n) e)))
    rw [Finset.sum_const_zero,add_zero] at he
    exact he

#print axioms FullReader.variable_leaf
end Response.SATModel.ReverseReport
