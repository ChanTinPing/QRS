module

public import TrueFourCycleMixedPrecedingAssay
@[expose] public section

/-! A physical birth has a unique trace position even if the same
canonical action is replayed across worlds. Recover its source-job
index from freshness, not from arbitrary action membership. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem first_fresh_invocation_position
    (P : Presentation O C g os) (seen : Finset ℕ)
    {full u v u' v' : List (Action C O)} {c c' : C} {o o' : O}
    (h : full = u ++ Action.invoke c o :: v)
    (h' : full = u' ++ Action.invoke c' o' :: v')
    (hThird : (visit P c o).third = (visit P c' o').third)
    (hFresh : (visit P c o).third ∉ advance P seen u)
    (hFresh' : (visit P c' o').third ∉ advance P seen u') :
    u = u' ∧ c = c' ∧ o = o' := by
  have forbid {a b A B : List (Action C O)} {x x' : C} {y y' : O}
      (hA : full = a++Action.invoke x y::A)
      (hB : full = b++Action.invoke x' y'::B)
      (hT : (visit P x y).third = (visit P x' y').third)
      (hNo : (visit P x' y').third ∉ advance P seen b) :
      ¬ a.length < b.length := by
    intro hLt
    have hp : (a++[Action.invoke x y]) <+: full := ⟨A,by simpa only [List.append_assoc,List.singleton_append] using hA.symm⟩
    have hq : b <+: full := ⟨Action.invoke x' y'::B,hB.symm⟩
    have hab : (a++[Action.invoke x y]) <+: b := by
      rcases List.prefix_or_prefix_of_prefix hp hq with h0 | h0
      · exact h0
      · have hEq : b = a++[Action.invoke x y] := h0.eq_of_length_le (by simp; omega)
        exact hEq ▸ List.prefix_rfl
    obtain ⟨s,hs⟩ := hab
    apply hNo
    rw [← hT,← hs,List.append_assoc,List.singleton_append,advance_append,advance_cons,stepSeen_invoke]
    exact advance_extends P _ _ (Finset.mem_insert_self _ _)
  have hu : u.length = u'.length := by
    have h₁ := forbid h h' hThird hFresh'
    have h₂ := forbid h' h hThird.symm hFresh
    omega
  have hh := h.symm.trans h'
  have hu' := List.append_inj_left hh hu
  have hHead := (List.cons.inj (List.append_inj_right hh hu)).1
  cases hHead
  exact ⟨hu',rfl,rfl⟩

theorem mixed_fresh_invocation_source_job
    (P : Presentation O C g os) (k : ℕ) (seen : Finset ℕ)
    (Js : List (MixedJob O C V))
    (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (i : Fin (mixedPhysicalBirths P k seen Js).length)
    {u v : List (Action C O)} {c : C} {o : O}
    (hTrace : mixedTrace P k Js = u++Action.invoke c o::v) :
    let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
    (visit P c o).third = L.label i →
    (visit P c o).third ∉ advance P seen u →
    ∃ pre J post before after, Js = pre ++ J::post ∧
      mixedBirthJobTag P k seen Js i = pre.length ∧
      mixedJobTrace P k J = before ++ Action.invoke c o :: after ∧
      u = mixedTrace P k pre ++ before := by
  dsimp only
  intro hLabel hFresh
  obtain ⟨pre,J,post,hJ,hTag,w,hw,_i,_b,_he,hWL,_⟩ :=
    mixedBirthJobTag_legitimate_registration P k seen Js hSeen hHost hCanon seed hSeed i false
  obtain ⟨before,after,c',o',hBlock,hW,hNo⟩ := firstIntro_actual_birth P hw
  have hPart : mixedTrace P k Js =
      (mixedTrace P k pre ++ before) ++ Action.invoke c' o'::(after ++ mixedTrace P k post) := by
    rw [hJ,mixedTrace_append]
    change mixedTrace P k pre ++ (mixedJobTrace P k J ++ mixedTrace P k post) = _
    rw [hBlock]
    simp only [List.append_assoc,List.cons_append]
  let L := (mixedTrace_chronology P k Js seen hSeen).birthLog P hHost hCanon hSeed
  have hPair : (i,false) = (_i,_b) := L.birth_code_injective _he
  have hi : i = _i := congrArg Prod.fst hPair
  have hWL' : w.third = L.label i := hi.symm ▸ hWL
  have hThird : (visit P c o).third = (visit P c' o').third :=
    hLabel.trans (hWL'.symm.trans (congrArg PivotVisit.third hW))
  have hh : (visit P c' o').third ∉ advance P seen (mixedTrace P k pre ++ before) := by
    simpa only [advance_append,← hW] using hNo
  obtain ⟨hu,rfl,rfl⟩ := first_fresh_invocation_position P seen hTrace hPart hThird hFresh hh
  exact ⟨pre,J,post,before,after,hJ,hTag,hBlock,hu⟩

end
end JSP960.TrueFourCycle

