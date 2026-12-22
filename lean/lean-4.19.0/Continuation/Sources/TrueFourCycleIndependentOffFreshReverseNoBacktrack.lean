module

public import TrueFourCycleIndependentOffFreshReverseTerminalAdmission
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def offFreshNoBacktrack : List ℕ → Prop
  | x::y::z::B => x≠z ∧ offFreshNoBacktrack (y::z::B)
  | _ => True

def offFreshEntranceAllowed (face : ℕ→ℕ→Offer) (x : ℕ) (p : Option Offer) : List ℕ → Prop
  | [] => True
  | y::_ => p≠some (face x y)

/-- The original parent exclusion in every slot follows from local
nonbacktracking of the real link and the one inherited entrance
exclusion. No restriction on previously unexamined clock rows. -/
theorem off_fresh_reverse_legal_of_nonbacktrack
    (G : Graph) (a : ℕ) (base : Offer) (Y : List ℕ) :
    ∀ x p, (x::Y).IsChain (offFreshPhysicalLink G a) →
      offFreshNoBacktrack (x::Y) →
      offFreshEntranceAllowed (offFreshTotalFace a base) x p Y →
      offFreshReverseLegal G a (offFreshTotalFace a base) x p Y := by
  induction Y with
  | nil => intro x p _ _ _; trivial
  | cons y Y ih =>
    intro x p hChain hNB hEntrance
    obtain ⟨hxy,hTail⟩ := List.isChain_cons_cons.mp hChain
    let face := offFreshTotalFace a base
    refine ⟨hxy,hEntrance,?_⟩
    apply ih y (some (face x y)) hTail
    · cases Y with
      | nil => trivial
      | cons z Y => exact hNB.2
    · cases Y with
      | nil => trivial
      | cons z Y =>
        change some (face x y)≠some (face y z)
        intro hEq
        have hyz : offFreshPhysicalLink G a y z := (List.isChain_cons_cons.mp hTail).1
        have hτ := Option.some.inj hEq
        change offFreshTotalFace a base x y=offFreshTotalFace a base y z at hτ
        rw [off_fresh_total_face_of_link G a base x y hxy,
          off_fresh_total_face_of_link G a base y z hyz] at hτ
        exact hNB.1 (off_fresh_face_backtrack_only a x y z
          hxy.2.1.symm hxy.2.2.1.symm hyz.2.2.1.symm hxy.1 hyz.1 hτ)

/-- A wholly simple link arm is nonbacktracking. The once-closed
case is separate, as only its last label is allowed to repeat. -/
theorem off_fresh_no_backtrack_of_nodup (Y : List ℕ) (h : Y.Nodup) :
    offFreshNoBacktrack Y := by
  induction Y with
  | nil => trivial
  | cons x Y ih =>
    cases Y with
    | nil => trivial
    | cons y Y =>
      cases Y with
      | nil => trivial
      | cons z Y =>
        have hBottom := List.nodup_cons.mp h
        change x≠z ∧ offFreshNoBacktrack (y::z::Y)
        exact ⟨fun he => hBottom.1 (by simp [he]),ih hBottom.2⟩

/-- The only extra label may be one final copy of the initial link
vertex. A cycle has at least three vertices before repeating it, so
every length-two test still avoids immediate backtracking. -/
theorem off_fresh_no_backtrack_of_simple_close (x y z : ℕ) (W : List ℕ)
    (h : (x::y::z::W).Nodup) :
    offFreshNoBacktrack ((x::y::z::W)++[x]) := by
  obtain ⟨hx,ht⟩ := List.nodup_cons.mp h
  have hEnd : ((y::z::W)++[x]).Nodup := by
    refine List.nodup_append'.mpr ⟨ht,by simp,?_⟩
    apply List.disjoint_left.mpr
    intro a ha ha'
    have hEq : a=x := by simpa only [List.mem_singleton] using ha'
    exact hx (hEq ▸ ha)
  change x≠z ∧ offFreshNoBacktrack ((y::z::W)++[x])
  exact ⟨fun he => hx (by simp [he]),off_fresh_no_backtrack_of_nodup _ hEnd⟩

#print axioms off_fresh_no_backtrack_of_simple_close
#print axioms off_fresh_reverse_legal_of_nonbacktrack
#print axioms off_fresh_no_backtrack_of_nodup
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
