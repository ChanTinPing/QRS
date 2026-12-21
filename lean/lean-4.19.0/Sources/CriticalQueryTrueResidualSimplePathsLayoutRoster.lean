module

public import CriticalQueryTrueResidualSimplePathsWordVertices
public import CriticalQueryTrueResidualSimplePathsLayoutMass
public import CriticalQueryTrueResidualSimplePathsFirstExtraEarly
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Relation TerminalInvariants RemovalProcess BookJointSurvival RemovalTerminalLaw
open BookPrivateCavity.SameM BookSingleSurvival Catalog Visits SeedAndAncestors
open ScaffoldClosure PriorCompetition PathLayout LongBin
open scoped Classical List
noncomputable section
universe u
variable {Root : Type u} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

def p3LayoutWords (X : Layout Root os L) : DegreeForkWords os := (X.stem,X.left,X.right)

def p3TwoClippedFoci (c r : Call Root g os L) (v : DegreeForkWords os) : Finset ℕ :=
  degreeFocusVertices (follow c (v.1++v.2.1))∪degreeFocusVertices (follow r (v.1++v.2.2))

def P3LateWordChart (g : Graph) {n : ℕ} (s : ℕ) (σ : ℝ) (w : Fin n) (V F : Finset ℕ)
    (xs : List Offer) : Prop :=
  ∃ B∈p3FocusBoundaryCandidates F V,B⊆V ∧ B.card≤10 ∧
    ∃ (hB : ∀ x∈B,x<n) (P : DegreeRolePlan (B.card+s) s) (f : Fin (B.card+s)→Fin n)
      (a : Fin (B.card+s)×Fin (B.card+s)),
      f∈degreePositiveChartEmbeddings (degreeLateSeedRoles B.card s) (degreeLateBoundaryPins B hB w)
        (insert a (degreeRoleEdges P)) g ∧
      xs.map faceVerts=degreeRoleDecode P f ∧
      t4RootedTemplateCount (degreeLateSeedRoles B.card s) (degreeLateBoundaryPins B hB w)
        (insert a (degreeRoleEdges P)) g < (n:ℝ)^σ

theorem p3_layout_clip_tapes (c r : Call Root g os L) (v : DegreeForkWords os)
    (hStem : v.1∈routes c v.1.length)
    (hLeft : v.2.1∈routes (follow c v.1) v.2.1.length)
    (hRight : v.2.2∈routes (follow r v.1) v.2.2.length)
    (d : ℕ) :
    let f := degreeForkClip d v
    degreeForkConcat f=(degreeForkConcat v).take d ∧
      p3TwoClippedFoci c r f=
        degreeFocusVertices (follow c ((v.1++v.2.1).take d)) ∪
        degreeFocusVertices (follow r ((v.1++v.2.2).take (min d v.1.length + (d-(v.1++v.2.1).length)))) := by
  dsimp only
  obtain ⟨_,hL,hR,hW,_⟩:=p3_fork_clipped_prefix c r v.1 v.2.1 v.2.2 hStem hLeft hRight d
  simp only [degree_take_min_length] at hW hL hR
  refine ⟨hW.symm,?_⟩
  simp only [Nat.sub_sub] at hR
  simp only [p3TwoClippedFoci,degreeForkClip,List.length_append,Nat.sub_sub,hL,hR]

end
end JSP960.TerminalDegreeAdaptive.ManySpines

