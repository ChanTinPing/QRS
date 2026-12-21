module

-- Source-only: validity of the actual finite open cell is precisely the genuine induced word support.
public import TrueFourCycleAdjacentNativeRoster
public import TrueFourCycleAdjacentOpenAnchoredWordChart
public import TrueFourCycleAdjacentOpenActiveCell
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

def adjacentLiteralOpenCellLive {L : ℕ} (G : Graph) (v : ℕ) (xs : Fin (L+1)↪ℕ) : Prop :=
  (∀ i,coneSpoke v xs i∈G.toFinset) ∧ (∀ i,coneRim xs i∈G.toFinset) ∧
    within (conePathVertices v xs) (conePathClosure xs::G).toFinset=conePathCore v xs

/-- The literal missing endpoint edge is geometric only. Under the
fixed wedge endpoints, no positivity condition beyond the genuine
induced support is needed for the canonical configuration. -/
theorem adjacent_open_canonical_valid_iff_live {n L : ℕ} (w : AdjacentWedgeKey n)
    (G : Graph) (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val) (hL : 2≤L) :
    let xs := x.val.val
    let fake := conePathClosure xs
    (Eligible (fake::G) w.triangle ∧
      (OpenWedgeChartCore.mk L xs).valid w.triangle (fake::G) w.v.val (w.roots 0).val fake) ↔
      adjacentLiteralOpenCellLive G w.v.val xs := by
  intro xs fake
  have h0 : xs 0=w.a.val := x.val.property.1
  have h1 : xs (Fin.last L)=w.c.val := x.val.property.2.1
  have hV : ∀ i,w.v.val≠xs i := x.property
  have hTriangle : faceVerts w.triangle={w.v.val,xs 0,xs (Fin.last L)} := by
    rw [h0,h1]
    exact w.triangle_verts
  have hFace : faceEdges w.triangle=conePathSeed w.v.val xs := by
    have h' := faceEdges_eq_of_three (t:=w.triangle) (x:=w.v.val) (y:=xs 0) (z:=xs (Fin.last L))
      (by simp [hTriangle]) (by simp [hTriangle]) (by simp [hTriangle]) (hV 0) (hV (Fin.last L))
      (by rw [h0,h1]; exact fun h=>w.property.2.2 (Fin.ext h))
    unfold conePathSeed conePathClosure
    exact h'.trans (by ext e; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto)
  have hRoot : (w.roots 0).val=coneSpoke w.v.val xs 0 := by
    change edge w.v.val w.a.val=edge w.v.val (xs 0)
    rw [h0]
  constructor
  · rintro ⟨_,hValid⟩
    have hCore : within (conePathVertices w.v.val xs) (fake::G).toFinset =
        conePathCore w.v.val xs := hValid.2.2.2.2.1
    have hMem (e : Edge) (he : e∈conePathCore w.v.val xs) (hNe : e≠fake) : e∈G.toFinset := by
      rw [←hCore] at he
      have hT := (Finset.mem_filter.mp he).1
      rw [List.toFinset_cons] at hT
      exact (Finset.mem_insert.mp hT).resolve_left hNe
    refine ⟨?_,?_,hCore⟩
    · intro i
      have he : coneSpoke w.v.val xs i∈conePathSpokes w.v.val xs :=
        Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact hMem _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ he))
        (fun h => by
          rw [h] at he
          exact conePathClosure_not_spoke w.v.val xs hV he)
    · intro i
      have he : coneRim xs i∈conePathRims xs :=
        Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact hMem _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ he))
        (fun h => by
          rw [h] at he
          exact conePathClosure_not_rim xs hL he)
  · rintro ⟨hs,_,hCore⟩
    have hElig : Eligible (fake::G) w.triangle := by
      apply eligible_iff_edges.mpr
      intro e he
      have he' := mem_faceEdges.mpr he
      rw [hFace] at he'
      simp only [conePathSeed,Finset.mem_insert,Finset.mem_singleton] at he'
      rcases he' with rfl|he'|he'
      · exact List.mem_cons_self
      · rw [he']
        exact List.mem_cons_of_mem _ (List.mem_toFinset.mp (hs 0))
      · rw [he']
        exact List.mem_cons_of_mem _ (List.mem_toFinset.mp (hs (Fin.last L)))
    exact ⟨hElig,hL,hV,hTriangle,hFace,hCore,hRoot,rfl⟩

/-- Literally unsupported words make a zero contribution to the canonical
prefix sum, before any analytic comparison or an absolute value. -/
theorem adjacent_open_canonical_not_live_zero {n L : ℕ} (w : AdjacentWedgeKey n)
    (h : PrefixTrace (lowerCommonSteps n))
    (x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val) (hL : 2≤L)
    (hDead : ¬adjacentLiteralOpenCellLive (host (physicalCompleteGraph n) h) w.v.val x.val.val) :
    nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) h=0 := by
  unfold nativeOpenWedgeCanonicalEffectiveCell
  dsimp only
  split
  · rename_i hg
    exact (hDead ((adjacent_open_canonical_valid_iff_live w _ x hL).mp
      ⟨hg.2.2.1,hg.2.2.2⟩)).elim
  · rfl

/-- The deterministic anchored roster can be filtered to genuine
induced physical words before applying the lifetime comparison. -/
theorem adjacent_open_canonical_sum_live_subtype {n L : ℕ} (w : AdjacentWedgeKey n)
    (h : PrefixTrace (lowerCommonSteps n)) (hL : 2≤L) :
    let G := host (physicalCompleteGraph n) h
    (∑ x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val,
      nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) h) =
      ∑ x : {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
        adjacentLiteralOpenCellLive G w.v.val x.val.val},
        nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val.val w.roots (fun _=>1) h := by
  classical
  intro G
  let X := ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val
  let pred : X→Prop := fun x=>adjacentLiteralOpenCellLive G w.v.val x.val.val
  let f : X→ℝ := fun x=>nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) h
  have hf := Fintype.sum_subtype_add_sum_subtype pred f
  have hZero : (∑ x : {x // ¬pred x},f x.val)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    exact adjacent_open_canonical_not_live_zero w h x.val hL x.property
  rw [hZero,add_zero] at hf
  exact hf.symm

#print axioms adjacent_open_canonical_valid_iff_live
#print axioms adjacent_open_canonical_not_live_zero
#print axioms adjacent_open_canonical_sum_live_subtype
end
end JSP960.TrueFourCycle
