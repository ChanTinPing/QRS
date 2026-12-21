module

public import TrueFourCycleIndependentOffFreshReverseNativeWord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- A canonical face for one directed link arc. The representation
sorts the underlying three vertices; it does not sort the orientation
bit of the continuing spoke. -/
def offFreshFace (a x y : ℕ) (hax : a≠x) (hay : a≠y) (hxy : x≠y) : Offer :=
  if h₁ : a<x then
    if h₂ : x<y then ⟨a,x,y,h₁,h₂⟩
    else if h₃ : a<y then ⟨a,y,x,h₃,by omega⟩
    else ⟨y,a,x,by omega,h₁⟩
  else if h₃ : a<y then ⟨x,a,y,by omega,h₃⟩
  else if h₂ : x<y then ⟨x,y,a,h₂,by omega⟩
  else ⟨y,x,a,by omega,by omega⟩

theorem off_fresh_face_exact (a x y : ℕ) (hax : a≠x) (hay : a≠y) (hxy : x≠y) :
    let τ := offFreshFace a x y hax hay hxy
    τ.edges.toFinset = {canonicalEdge a x,canonicalEdge a y,canonicalEdge x y} ∧
    degreeGateThird (canonicalEdge a x) τ = y ∧ canonicalEdge a y ≠ canonicalEdge a x := by
  intro τ
  dsimp only [τ,offFreshFace]
  split_ifs with h₁ h₂ h₃
  all_goals
    have hax' : a≠x := hax
    have hxa' : x≠a := Ne.symm hax
    have hay' : a≠y := hay
    have hya' : y≠a := Ne.symm hay
    have hxy' : x≠y := hxy
    have hyx' : y≠x := Ne.symm hxy
    by_cases hAX : a≤x <;> by_cases hAY : a≤y <;> by_cases hXY : x≤y
    all_goals first | omega | skip
    all_goals
      simp [Offer.edges,degreeGateThird,canonicalEdge,hax',hxa',hay',hya',hxy',hyx',
        min_def,max_def,hAX,hAY,hXY]
    all_goals
      ext e
      simp [or_comm,or_left_comm,or_assoc]

theorem off_fresh_face_in_live_roster (G : Graph) (T : Finset Offer)
    (complete : ∀ τ, Eligible G τ → τ∈T) (a x y : ℕ)
    (h : offFreshPhysicalLink G a x y) :
    let τ := offFreshFace a x y h.2.1.symm h.2.2.1.symm h.1
    τ∈T ∧ degreeGateOrderedState (a,x) ∈ τ.edges ∧
    degreeGateOrderedState (a,y) ∈ τ.edges ∧
    degreeGateOrderedState (a,y) ≠ degreeGateOrderedState (a,x) := by
  intro τ
  obtain ⟨hE,_,hNe⟩ := off_fresh_face_exact a x y h.2.1.symm h.2.2.1.symm h.1
  change τ.edges.toFinset = _ at hE
  refine ⟨complete τ (eligible_iff_edges.mpr ?_),?_,?_,hNe⟩
  · intro e he
    have hm := List.mem_toFinset.mpr he
    rw [hE] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact List.mem_toFinset.mp h.2.2.2.1
    · exact List.mem_toFinset.mp h.2.2.2.2.1
    · exact List.mem_toFinset.mp h.2.2.2.2.2
  · apply List.mem_toFinset.mp
    rw [hE]
    simp [degreeGateOrderedState]
  · apply List.mem_toFinset.mp
    rw [hE]
    simp [degreeGateOrderedState]

theorem off_fresh_face_swap (a x y : ℕ) (hax : a≠x) (hay : a≠y) (hxy : x≠y) :
    offFreshFace a x y hax hay hxy = offFreshFace a y x hay hax hxy.symm := by
  unfold offFreshFace
  split_ifs <;> first | rfl | omega

theorem off_fresh_face_backtrack_only (a x y z : ℕ)
    (hax : a≠x) (hay : a≠y) (haz : a≠z) (hxy : x≠y) (hyz : y≠z)
    (h : offFreshFace a x y hax hay hxy = offFreshFace a y z hay haz hyz) :
    x=z := by
  have h₁ := (off_fresh_face_exact a y x hay hax hxy.symm).2.1
  have h₂ := (off_fresh_face_exact a y z hay haz hyz).2.1
  rw [off_fresh_face_swap a x y hax hay hxy] at h
  exact h₁.symm.trans ((congrArg (degreeGateThird (canonicalEdge a y)) h).trans h₂)

#print axioms off_fresh_face_backtrack_only
#print axioms off_fresh_face_exact
#print axioms off_fresh_face_in_live_roster
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
