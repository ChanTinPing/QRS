module

-- Source-only: exact oriented-endpoint L1 transport on the original accepted host.
public import TrueFourCycleAdjacentNativeGramFromField
public import TrueFourCycleAdjacentTrueRowGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

def adjacentEdgeOrientation {n : ℕ} {g : Graph}
    (hOrd : ∀ e∈g.toFinset,e.1<e.2) (hLim : ∀ e∈g.toFinset,e.2<n) :
    CutEdge g×Bool ↪ Fin n×Fin n := by
  let low (e : CutEdge g) : Fin n := ⟨e.val.1,(hOrd e.val e.property).trans (hLim e.val e.property)⟩
  let high (e : CutEdge g) : Fin n := ⟨e.val.2,hLim e.val e.property⟩
  refine ⟨fun x=>if x.2 then (high x.1,low x.1) else (low x.1,high x.1),?_⟩
  rintro ⟨e,b⟩ ⟨f,c⟩ h
  cases b <;> cases c
  · have h₁ : e.val.1=f.val.1 := congrArg (fun x : Fin n×Fin n=>x.1.val) h
    have h₂ : e.val.2=f.val.2 := congrArg (fun x : Fin n×Fin n=>x.2.val) h
    exact Prod.ext (Subtype.ext (Prod.ext h₁ h₂)) rfl
  · have h₁ : e.val.1=f.val.2 := congrArg (fun x : Fin n×Fin n=>x.1.val) h
    have h₂ : e.val.2=f.val.1 := congrArg (fun x : Fin n×Fin n=>x.2.val) h
    have hE := hOrd _ e.property
    have hF := hOrd _ f.property
    omega
  · have h₁ : e.val.2=f.val.1 := congrArg (fun x : Fin n×Fin n=>x.1.val) h
    have h₂ : e.val.1=f.val.2 := congrArg (fun x : Fin n×Fin n=>x.2.val) h
    have hE := hOrd _ e.property
    have hF := hOrd _ f.property
    omega
  · have h₁ : e.val.2=f.val.2 := congrArg (fun x : Fin n×Fin n=>x.1.val) h
    have h₂ : e.val.1=f.val.1 := congrArg (fun x : Fin n×Fin n=>x.2.val) h
    exact Prod.ext (Subtype.ext (Prod.ext h₂ h₁)) rfl

theorem adjacent_edge_orientation_exact {n : ℕ} {g : Graph}
    (hOrd : ∀ e∈g.toFinset,e.1<e.2) (hLim : ∀ e∈g.toFinset,e.2<n)
    (e : CutEdge g) (b : Bool) :
    let z := adjacentEdgeOrientation hOrd hLim (e,b)
    z.1≠z.2 ∧ edge z.1.val z.2.val=e.val := by
  intro z
  have hE := hOrd e.val e.property
  cases b
  · change ¬ _ ∧ edge e.val.1 e.val.2=e.val
    refine ⟨fun H=>hE.ne (congrArg Fin.val H),?_⟩
    exact (edge_of_le hE.le).trans (Prod.eta e.val)
  · change ¬ _ ∧ edge e.val.2 e.val.1=e.val
    refine ⟨fun H=>hE.ne' (congrArg Fin.val H),?_⟩
    rw [edge_comm]
    exact (edge_of_le hE.le).trans (Prod.eta e.val)

theorem adjacent_edge_orientation_image {n : ℕ} {g : Graph}
    (hOrd : ∀ e∈g.toFinset,e.1<e.2) (hLim : ∀ e∈g.toFinset,e.2<n) :
    (univ : Finset (CutEdge g×Bool)).map (adjacentEdgeOrientation hOrd hLim)=
      (univ : Finset (Fin n×Fin n)).filter
       (fun z=>z.1≠z.2 ∧ edge z.1.val z.2.val∈g.toFinset) := by
  ext z
  constructor
  · intro hz
    obtain ⟨⟨e,b⟩,_,rfl⟩ := mem_map.mp hz
    have h := adjacent_edge_orientation_exact hOrd hLim e b
    exact mem_filter.mpr ⟨mem_univ _,h.1,h.2.symm ▸ e.property⟩
  · intro hz
    obtain ⟨_,hne,hE⟩ := mem_filter.mp hz
    let e : CutEdge g := ⟨edge z.1.val z.2.val,hE⟩
    rcases lt_or_gt_of_ne hne with hl|hr
    · refine mem_map.mpr ⟨(e,false),mem_univ _,?_⟩
      have he : e.val=(z.1.val,z.2.val) := edge_of_le (show z.1.val≤z.2.val from hl.le)
      exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
    · refine mem_map.mpr ⟨(e,true),mem_univ _,?_⟩
      have he : e.val=(z.2.val,z.1.val) := (edge_comm _ _).trans (edge_of_le (show z.2.val≤z.1.val from hr.le))
      exact Prod.ext (Fin.ext (congrArg Prod.snd he)) (Fin.ext (congrArg Prod.fst he))

/-- Each occupied physical edge contributes exactly twice, with its two
ordered endpoints. The nonedge and diagonal terms are literally zero. -/
theorem adjacent_edge_value_sum_oriented {n : ℕ} {g : Graph}
    (hOrd : ∀ e∈g.toFinset,e.1<e.2) (hLim : ∀ e∈g.toFinset,e.2<n)
    (f : CutEdge g→ℝ) :
    (∑ x : Fin n,∑ y : Fin n,adjacentNativePrivateAdjacency n g f x y)=2*(∑ e,f e) := by
  let φ : CutEdge g×Bool↪Fin n×Fin n := adjacentEdgeOrientation hOrd hLim
  let F (z : Fin n×Fin n) := adjacentNativePrivateAdjacency n g f z.1 z.2
  have hSmall : (univ : Finset (CutEdge g×Bool)).map φ⊆univ := subset_univ _
  have hZero (z : Fin n×Fin n) (_ : z∈(univ : Finset (Fin n×Fin n)))
      (hz : z∉(univ : Finset (CutEdge g×Bool)).map φ) : F z=0 := by
    have he : ¬(z.1≠z.2 ∧ canonicalEdge z.1.val z.2.val∈g.toFinset) := by
      intro h
      apply hz
      rw [show φ=adjacentEdgeOrientation hOrd hLim from rfl,adjacent_edge_orientation_image]
      exact mem_filter.mpr ⟨mem_univ _,h⟩
    simp only [F,adjacentNativePrivateAdjacency,dite_eq_right he]
  have hRead (e : CutEdge g) (b : Bool) : F (φ (e,b))=f e := by
    have H := adjacent_edge_orientation_exact hOrd hLim e b
    let z := φ (e,b)
    have he : canonicalEdge z.1.val z.2.val=e.val := H.2
    have hP : z.1≠z.2 ∧ canonicalEdge z.1.val z.2.val∈g.toFinset :=
      ⟨H.1,he.symm ▸ e.property⟩
    change F z=f e
    simp only [F,adjacentNativePrivateAdjacency,dite_eq_left hP]
    exact congrArg f (Subtype.ext he)
  calc
    _ = ∑ z : Fin n×Fin n,F z := (Fintype.sum_prod_type F).symm
    _ = ∑ z∈(univ : Finset (CutEdge g×Bool)).map φ,F z :=
      (Finset.sum_subset hSmall hZero).symm
    _ = ∑ z : CutEdge g×Bool,F (φ z) := Finset.sum_map _ _ _
    _ = ∑ e : CutEdge g,∑ b : Bool,F (φ (e,b)) := Fintype.sum_prod_type _
    _ = ∑ e : CutEdge g,2*f e := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [hRead,Fintype.sum_bool,two_mul]
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem native_adjacent_ordered_passive_error_exact {n : ℕ} (g : Graph) (hg : Canonical g)
    (hLim : ∀ e∈g.toFinset,e.2<n) (m : CutEdge g→ℝ) :
    let L := signedCenter (fun x y : Fin n=>
      rawResourceMarginal (liveProposals (physicalCompleteOffers n) g) g (edge x.val y.val) 1)
      (nativePrefixMeanDensity n g)
    let B := signedCenter (adjacentNativePrivateAdjacency n g m) (nativePrefixMeanDensity n g)
    (∑ x,∑ y,|L x y-B x y|)=
      2*(∑ e : CutEdge g,|rawResourceMarginal (liveProposals (physicalCompleteOffers n) g)
        g e.val 1-m e|) := by
  intro L B
  let d (e : CutEdge g) :=
    |rawResourceMarginal (liveProposals (physicalCompleteOffers n) g) g e.val 1-m e|
  have hD (x y : Fin n) : |L x y-B x y|=adjacentNativePrivateAdjacency n g d x y := by
    by_cases hxy : x=y
    · subst y
      have H := native_adjacent_raw_passive_supported g hg x x
      simp only [prefixAdjacency,ne_self_iff_false,false_and,ite_false] at H
      have H0 : rawResourceMarginal (liveProposals (physicalCompleteOffers n) g) g
          (edge x.val x.val) 1=0 := le_antisymm H.2 H.1
      simp [L,B,signedCenter,adjacentNativePrivateAdjacency,H0]
    · by_cases he : canonicalEdge x.val y.val∈g.toFinset
      · have hOcc : x≠y ∧ canonicalEdge x.val y.val∈g.toFinset := ⟨hxy,he⟩
        have hEdge : edge x.val y.val=canonicalEdge x.val y.val := rfl
        simp only [L,B,signedCenter,ite_eq_right hxy,sub_zero,adjacentNativePrivateAdjacency,dite_eq_left hOcc,d,hEdge]
        congr 1
        ring
      · have H := native_adjacent_raw_passive_supported g hg x y
        have hE : canonicalEdge x.val y.val∉g := fun h=>he (List.mem_toFinset.mpr h)
        simp only [prefixAdjacency,hE,and_false,ite_false] at H
        have H0 := le_antisymm H.2 H.1
        simp [L,B,signedCenter,hxy,adjacentNativePrivateAdjacency,he,H0]
  simp_rw [hD]
  exact adjacent_edge_value_sum_oriented (fun e he=>hg e (List.mem_toFinset.mp he)) hLim d

#print axioms native_adjacent_ordered_passive_error_exact
end
end JSP960.TrueFourCycle
