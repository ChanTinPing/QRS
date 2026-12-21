module

public import TerminalDegreeLongCutRoleCount
public import TerminalDegreeChronologicalRoleCode
@[expose] public section

/-! Word counting for the actual fixed-size tail of a retained ancestry.
Every frozen cutoff suffix word is decoded from its physical labelling
and a bounded legal chronology. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_chart_chronology_resized
    (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    (n : ℕ) (hU : ∀ z∈U.toList++zs,z<n)
    {k m : ℕ} (hk : (U.toList++zs).length=k) (hm : zs.length=m) :
    ∃ (P : DegreeRolePlan k m) (f : Fin k→Fin n),
      Function.Injective f ∧ (∀ i,(f i).val=(U.toList++zs).get (Fin.cast hk.symm i)) ∧
      (∀ j,(P j).1.val=U.card+j.val ∧ (P j).2.1<(P j).1 ∧
        (P j).2.2<(P j).1 ∧ (P j).2.1≠(P j).2.2) ∧
      (∀ j,0<j.val → (P j).2.1.val=U.card+j.val-1 ∨ (P j).2.2.val=U.card+j.val-1) ∧
      (∀ v∈degreeRoleEdges P,edge (f v.1).val (f v.2).val∈g.toFinset) ∧
      os.map faceVerts=degreeRoleDecode P f := by
  subst k
  subst m
  exact degree_actual_chart_chronological_role_code g U last zs es os h hFresh n hU

theorem degree_keep_subset_as_embedding {k n : ℕ} (g : Graph)
    (R : Finset (Fin k)) (ρ f : Fin k→Fin n) (E : Finset (Fin k×Fin k))
    (hInj : Function.Injective f) (hPins : ∀ i∈R,f i=ρ i)
    (hE : ∀ v∈E,edge (f v.1).val (f v.2).val∈g.toFinset) :
    f∈degreePositiveChartEmbeddings R ρ E g := by
  classical
  unfold degreePositiveChartEmbeddings liveRootedExtensions
  apply mem_filter.mpr
  refine ⟨?_,?_⟩
  · simpa [t4RootedRoster] using And.intro hInj hPins
  · intro e he
    obtain ⟨v,hv,rfl⟩:=mem_image.mp he
    exact List.mem_toFinset.mp (hE v hv)

def degreeLongLegalPlan (B L : ℕ) (P : DegreeRolePlan (B+L+1) (L+1)) : Prop :=
  (∀ i,(P i).1=degreeLongBirthRole B L i ∧ (P i).2.1<(P i).1 ∧
    (P i).2.2<(P i).1 ∧ (P i).2.1≠(P i).2.2) ∧
  (∀ (i : Fin (L+1)), 0 < i.val → (P i).2.1.val=B+i.val-1 ∨ (P i).2.2.val=B+i.val-1)

theorem degree_actual_long_chart_with_pins
    (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) (hFresh : degreeFreshAlong U zs)
    {L n : ℕ} (hm : zs.length=L+1) (hU : ∀ z∈U.toList++zs,z<n)
    (ρ : Fin (U.card+L+1)→Fin n)
    (hPins : ∀ i∈degreeLongRootRoles U.card L,
      (U.toList++zs)[i.val]'(by have hI:=i.2; simp only [List.length_append,length_toList,hm]; omega)=(ρ i).val) :
    ∃ (P : DegreeRolePlan (U.card+L+1) (L+1)) (f : Fin (U.card+L+1)→Fin n),
      degreeLongLegalPlan U.card L P ∧
      f∈degreePositiveChartEmbeddings (degreeLongRootRoles U.card L) ρ
        (degreeRoleTestEdges P (degreeLongRootRoles U.card L)) g ∧
      os.map faceVerts=degreeRoleDecode P f := by
  classical
  have hs : (U.toList++zs).length=U.card+L+1 := by
    simp only [List.length_append,length_toList,hm]
    omega
  obtain ⟨P,f,hInj,hLabel,hP,hPrev,hE,hTape⟩ :=
    degree_chart_chronology_resized g U last zs es os h hFresh n hU hs hm
  refine ⟨P,f,⟨?_,hPrev⟩,?_,hTape⟩
  · intro i
    exact ⟨Fin.ext (hP i).1,(hP i).2⟩
  · apply degree_keep_subset_as_embedding g _ ρ f _ hInj
    · intro i hi
      exact Fin.ext ((hLabel i).trans (hPins i hi))
    · intro v hv
      exact hE _ (mem_filter.mp hv).1

theorem degree_long_words_count_at_cut
    {K B L n : ℕ} {σ D : ℝ} {g : Graph}
    (hCut : ¬t4RootedBoundedSizeBad K σ n g) (hk : B+L+1≤K)
    (hn : 0<(n:ℝ)) (hp : 0<t4CutP n) (hp1 : t4CutP n≤1)
    (hD : D=(n:ℝ)*(t4CutP n)^2)
    (hD1 : 1≤D) (hSmall : D^(L+1)≤(n:ℝ)*t4CutP n) (hL : 0<L)
    (ρ : Fin (B+L+1)→Fin n) (W : Finset (List Offer))
    (hCover : ∀ word∈W, ∃ (P : DegreeRolePlan (B+L+1) (L+1)) (f : Fin (B+L+1)→Fin n),
      degreeLongLegalPlan B L P ∧
      f∈degreePositiveChartEmbeddings (degreeLongRootRoles B L) ρ
        (degreeRoleTestEdges P (degreeLongRootRoles B L)) g ∧
      word.map faceVerts=degreeRoleDecode P f) :
    (W.card:ℝ) ≤ (Fintype.card (DegreeRolePlan (B+L+1) (L+1)):ℝ)*(n:ℝ)^σ := by
  classical
  let R := degreeLongRootRoles B L
  let C := (univ : Finset (DegreeRolePlan (B+L+1) (L+1))).filter (degreeLongLegalPlan B L)
  let E (P : DegreeRolePlan (B+L+1) (L+1)) := degreeRoleTestEdges P R
  have hB (P) (hP : P∈C) : t4RootedTemplateCount R ρ (E P) g ≤ (n:ℝ)^σ := by
    obtain ⟨h1,h2⟩ := (mem_filter.mp hP).2
    exact (degree_long_cut_role_count hCut hk hn hp hp1 hD hD1 hSmall hL P
      (fun i=>(h1 i).1) (fun i=>(h1 i).2.1) (fun i=>(h1 i).2.2.1)
      (fun i=>(h1 i).2.2.2) h2 ρ).le
  calc
    _ ≤ ∑ P∈C,t4RootedTemplateCount R ρ (E P) g := by
      apply degree_rooted_chart_count_via_codes C W g R ρ E degreeRoleDecode
      intro w hw
      obtain ⟨P,f,hP,hF,hW⟩:=hCover w hw
      exact ⟨P,mem_filter.mpr ⟨mem_univ _,hP⟩,f,hF,hW⟩
    _ ≤ (C.card:ℝ)*(n:ℝ)^σ := by simpa [nsmul_eq_mul] using (sum_le_sum hB)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ C)) (Real.rpow_nonneg hn.le _)

#print axioms degree_actual_long_chart_with_pins
#print axioms degree_long_words_count_at_cut
end
end JSP960.TerminalDegreeAdaptive
