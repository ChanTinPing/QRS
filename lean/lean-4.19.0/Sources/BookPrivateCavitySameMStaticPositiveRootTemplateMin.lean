module

public import BookPrivateCavitySameMStaticPositiveRootTemplateActual
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def t4RootedLocalScale {L : Type*} [Fintype L] [DecidableEq L]
    (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L)) (D : Finset L) : ℝ :=
  (n:ℝ)^D.card*p^(exposedTestEdges E R D).card

def t4RootedLocalScales {L : Type*} [Fintype L] [DecidableEq L]
    (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L)) : Finset ℝ :=
  ((univ \ R).powerset).image (t4RootedLocalScale n p R E)

theorem t4RootedLocalScales_nonempty {L : Type*} [Fintype L] [DecidableEq L]
    (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L)) :
    (t4RootedLocalScales n p R E).Nonempty :=
  ⟨t4RootedLocalScale n p R E ∅,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩

def t4RootedMin {L : Type*} [Fintype L] [DecidableEq L]
    (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L)) : ℝ :=
  (t4RootedLocalScales n p R E).min' (t4RootedLocalScales_nonempty n p R E)

theorem t4RootedMin_pos {L : Type*} [Fintype L] [DecidableEq L]
    {n : ℕ} (hn : 0<n) {p : ℝ} (hp : 0<p) (R : Finset L) (E : Finset (L×L)) :
    0<t4RootedMin n p R E := by
  have hm : t4RootedMin n p R E ∈ t4RootedLocalScales n p R E := min'_mem _ _
  obtain ⟨D,_,hD⟩ := mem_image.mp hm
  rw [←hD]
  unfold t4RootedLocalScale
  positivity

theorem t4RootedMin_le {L : Type*} [Fintype L] [DecidableEq L]
    (n : ℕ) (p : ℝ) (R : Finset L) (E : Finset (L×L))
    (D : Finset L) (hD : D⊆univ \ R) :
    t4RootedMin n p R E≤t4RootedLocalScale n p R E D :=
  min'_le _ _ (mem_image.mpr ⟨D,mem_powerset.mpr hD,rfl⟩)
end
end JSP960.BookPrivateCavity.SameM
