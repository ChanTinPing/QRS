module

public import Response.Regular.OverlapLift
public import Response.Regular.ForestMiddle
@[expose] public section

open Finset Real Response.ER Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular

variable {V I C : Type} [Fintype V] [Fintype C] [DecidableEq C] {k n : ℕ} {δ : ℝ}

def closeFrequency (k : ℝ) (n : ℕ) (δ : ℝ) (a : V → C) :=
  ∀ i, |lineMass k a i-1| ≤ min δ (1/((n:ℝ)+1))

def hardFrequency (k : ℝ) (δ : ℝ) (a : V → Option C) :=
  ∀ i, 1-δ ≤ lineMass k a (some i)

theorem lifted_middle (hd : 0 < δ) {a b : V → Option (Fin k)} {f g : V → Fin k}
    (ha : liftsHard a f) (hb : liftsHard b g)
    (ma : hardFrequency k δ a) (mb : hardFrequency k δ b)
    (lf : closeFrequency k n δ f) (lg : closeFrequency k n δ g)
    (mid : MiddleCase (5*δ) (hardOverlap k a b)) :
    jointMap f g ∈ middleFamily V k n δ := by
  have w := overlap_lift (Nat.cast_nonneg (α:=ℝ) k) ha hb
  obtain ⟨⟨i,j,l⟩,⟨m,u⟩⟩ := mid
  refine mem_filter.mpr ⟨mem_univ _,⟨?_,?_⟩,⟨i,j,?_⟩,m,?_⟩
  · intro x
    rw [(overlap_margins _ _ _ _).1]
    exact (le_min_iff.mp (lf x)).2
  · intro x
    rw [(overlap_margins _ _ _ _).2]
    exact (le_min_iff.mp (lg x)).2
  · exact (show δ ≤ 5*δ by linarith).trans (l.trans (w i j).1)
  · intro x
    have l1 := (abs_le.mp (le_min_iff.mp (lf m)).1).2
    have l2 := (abs_le.mp (le_min_iff.mp (lg x)).1).2
    linarith only [l1,l2,(w m x).2,ma m,mb x,u x]

omit [DecidableEq C] in
theorem colours_lift {T : Type} [Fintype T] {G : Net I V}
    {a : I → Option C} {h : V → Option C} {f : V → C}
    {F : T → V → C → ℝ} (valid : G.Valid a h) (m : f ∈ G.colours F δ a) :
    liftsHard h f := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp m
  intro v i hi
  exact ((valid.centre v i).mp hi _).mp (b.property.1 v)

end Response.Regular
