module

public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedTips
public import TrueFourCycleNativeMarkedCoreOwner
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Finset Set
open scoped Classical
noncomputable section

/-- A valid physical cone is a labelled simple path in its actual star link.
Only ownership geometry and positive support are used. -/
theorem effective_proxy_native_cone_spokes
    {L : ℕ} {T : Offer} {g : Graph} {first : Edge}
    (u : GraphVertex g) (xs : Fin (L+1)↪ℕ)
    (h : (OwnedMarkedCore.cone u.val L xs).valid T g first) :
    ∃ y : Fin (L+1)↪effectivePhysicalSpoke g u,
      (∀ j,offEndpoint u.val (y j).1.1=xs j) ∧
      ∀ j : Fin L,∀ D : ℝ,effectivePhysicalLink g u D (y j.castSucc) (y j.succ)=D⁻¹ := by
  have hNe (i : Fin (L+1)) : u.val≠xs i := h.2.1 i
  have hCore : conePathCore u.val xs⊆g.toFinset := by
    intro e he
    rw [←h.2.2.2.2.1] at he
    exact (Finset.mem_filter.mp he).1
  have hSp (i : Fin (L+1)) : edge u.val (xs i)∈g.toFinset :=
    hCore (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
  have hRi (i : Fin L) : edge (xs i.castSucc) (xs i.succ)∈g.toFinset :=
    hCore (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
  let f (i : Fin (L+1)) : effectivePhysicalSpoke g u :=
    ⟨⟨edge u.val (xs i),hSp i⟩,by
      change (edge u.val (xs i)).1=u.val ∨ (edge u.val (xs i)).2=u.val
      rcases le_total u.val (xs i) with H|H
      · left; simp [edge,min_eq_left H]
      · right; simp [edge,max_eq_left H]⟩
  have hf (i : Fin (L+1)) : offEndpoint u.val (f i).1.1=xs i := by
    change offEndpoint u.val (edge u.val (xs i))=xs i
    rcases lt_or_gt_of_ne (hNe i) with H|H
    · simp [offEndpoint,edge,min_eq_left H.le,max_eq_right H.le]
    · simp [offEndpoint,edge,min_eq_right H.le,max_eq_left H.le,ne_of_lt H]
  refine ⟨⟨f,?_⟩,hf,?_⟩
  · intro i j H
    apply xs.injective
    rw [←hf i,←hf j,H]
  · intro j D
    have hJ : xs j.castSucc≠xs j.succ := by
      intro H
      have H' := congrArg Fin.val (xs.injective H)
      change j.val = j.val + 1 at H'
      omega
    exact (show effectivePhysicalLink g u D (f j.castSucc) (f j.succ) = D⁻¹ from by
      unfold effectivePhysicalLink
      rw [hf, hf]
      simp [hJ,hRi j])

theorem effective_proxy_simple_word_preterminal_ne {I : Type*} (k : ℕ)
    (w : Fin (k+3)↪I) :
    effectiveWalkTarget (w 0) (fun j : Fin k=>w ⟨j.val+1,by omega⟩)≠w (Fin.last (k+2)) := by
  cases k with
  | zero =>
    intro h
    have he := congrArg Fin.val (w.injective h)
    change (0:ℕ)=2 at he
    omega
  | succ k =>
    intro h
    have he := congrArg Fin.val (w.injective h)
    change k+1=k+3 at he
    omega

#print axioms effective_proxy_native_cone_spokes
#print axioms effective_proxy_simple_word_preterminal_ne
end
end JSP960.TrueFourCycle

