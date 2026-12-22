module

-- Source-only: the exact same limiting measure at every actual open conduit port.
public import TrueFourCycleAdjacentOpenWordChart
public import TrueFourCycleEffectiveSignedResourceProxyPathAbsentRimLaw
public import TrueFourCycleEffectiveFactorPathWeights
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

def adjacentOpenNamedRim {g : Graph} {v L : ℕ}
    (x : AdjacentOpenRealLabels g v L) (i : Fin L) : CutEdge g :=
  ⟨coneRim x.val i,x.property.2 i⟩

def adjacentOpenNamedSpoke {g : Graph} {v L : ℕ}
    (x : AdjacentOpenRealLabels g v L) (i : Fin (L+1)) : CutEdge g :=
  ⟨coneSpoke v x.val i,x.property.1 i⟩

def adjacentOpenNamedPort {g : Graph} {v L : ℕ}
    (x : AdjacentOpenRealLabels g v L) : EffectivePathLifeKey L→CutEdge g
  | .inl i=>adjacentOpenNamedSpoke x i
  | .inr i=>adjacentOpenNamedRim x i

/-- The physical word uses exactly the same real resource at every
spoke and rim position. In particular no fictitious closure law is
present in the active product. -/
theorem adjacent_open_named_port_is_word_law {g : Graph} (v : GraphVertex g) {L : ℕ}
    (x : AdjacentOpenRealLabels g v.val L) (P : CutEdge g→Measure ℝ)
    (i : EffectivePathLifeKey L) :
    let A := adjacentOpenLabelsEmbedding g v L x
    effectiveLabelPathLifetimes A (fun e=>P e.val)
      (effectiveProxyFullRimLaw g v P) i=P (adjacentOpenNamedPort x i) := by
  intro A
  cases i with
  | inl i => rfl
  | inr i =>
      have h₁ : offEndpoint v.val ((A i.castSucc).val.val)=x.val i.castSucc :=
        adjacent_open_labels_embedding_offendpoint g v L x i.castSucc
      have h₂ : offEndpoint v.val ((A i.succ).val.val)=x.val i.succ :=
        adjacent_open_labels_embedding_offendpoint g v L x i.succ
      have hR : edge (x.val i.castSucc) (x.val i.succ)∈g.toFinset := x.property.2 i
      have hD : x.val i.castSucc≠x.val i.succ := by
        intro h
        have H : i.val=i.val+1 := congrArg Fin.val (x.val.injective h)
        omega
      change effectiveProxyFullRimLaw g v P (A i.castSucc) (A i.succ)=P (adjacentOpenNamedRim x i)
      unfold effectiveProxyFullRimLaw
      dsimp only
      have hChoice : offEndpoint v.val (A i.castSucc).val.val≠offEndpoint v.val (A i.succ).val.val ∧
          edge (offEndpoint v.val (A i.castSucc).val.val) (offEndpoint v.val (A i.succ).val.val)∈g.toFinset := by
        rw [h₁,h₂]
        exact ⟨hD,hR⟩
      rw [dite_eq_left hChoice]
      exact congrArg P (Subtype.ext (congrArg₂ edge h₁ h₂))

theorem adjacent_open_rim_field_is_same_root_law {g : Graph} (v : GraphVertex g)
    (P : CutEdge g→Measure ℝ) (m : CutEdge g→ℝ→ℝ)
    (hP : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (P e) t=m e t) :
    ∀ t∈Icc (0:ℝ) 1,
    effectiveLifetimeTransition (fun e : effectivePhysicalSpoke g v=>P e.val)
      (effectiveProxyFullRimLaw g v P) t =
      fun x y=>m y.val t*effectiveProxyRimField g v m x y t := by
  intro t ht
  ext x y
  unfold effectiveLifetimeTransition
  rw [hP _ t ht,effective_proxy_full_rim_law_physical _ _ _ _ _ ht.1]
  congr 1
  unfold effectiveProxyRimField
  dsimp only
  split <;> rename_i hL
  · rw [hP _ t ht]
  · rfl

#print axioms adjacent_open_named_port_is_word_law
#print axioms adjacent_open_rim_field_is_same_root_law
end
end JSP960.TrueFourCycle
