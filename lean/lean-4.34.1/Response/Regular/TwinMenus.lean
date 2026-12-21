module

public import Response.Regular.TwinMean
@[expose] public section

open Finset Equiv Response.ER Response.ER.Warning Response.ER.Balance
open scoped Classical
noncomputable section
namespace Response.Regular.Twin
variable {V C S T L : Type}

abbrev Menu (G : Net S V) (m : S → Option C) (v : V) := {c // G.allowed m v c}

def listMean [Fintype C] (G : Net S V) (m : S → Option C) (f : T → V → C → ℝ)
    (t : T) (v : V) := mean (fun c : Menu G m v => f t v c.val)

def colours [Fintype V] [Fintype C] (G : Net S V) (f : T → V → C → ℝ)
    (δ : ℝ) (m : S → Option C) :=
  univ.filter fun a : V → C => G.admissible m a ∧
    ∀ t, |∑ v, (f t v (a v) - listMean G m f t v)| ≤ δ

structure TwoChoices (G : Net S V) (m : S → Option C) (h : V → Option C)
    (D : V → Bool → C) : Prop where
  fits : ∀ v b, G.allowed m v (D v b)
  distinct : ∀ v, h v = none → D v false ≠ D v true

def pairMean (f : T → V → C → ℝ) (D : V → Bool → C) (t : T) (v : V) :=
  (f t v (D v false) + f t v (D v true))/2

theorem starting_pair {G : Net S V} {m : S → Option C} {h : V → Option C}
    (H : G.Valid m h) :
    ∃ D : (v : V) → Bool → Menu G m v, ∀ v, h v = none → D v false ≠ D v true := by
  choose x hx using H.live
  have other (v : V) : ∃ c, G.allowed m v c ∧ (h v = none → x v ≠ c) := by
    by_cases q : h v = none
    · obtain ⟨a,ha,ne⟩ := H.alternative q (x v)
      exact ⟨a,ha,fun _ => ne.symm⟩
    exact ⟨x v,hx v,fun e => (q e).elim⟩
  choose y hy using other
  refine ⟨fun v b => if b then ⟨y v,(hy v).1⟩ else ⟨x v,hx v⟩,?_⟩
  intro v hv e
  exact (hy v).2 hv (congrArg Subtype.val e)

def permuteChoices {A : V → Type} (v : V) (x y : A v) :
    Perm ((i : V) → Perm (A i)) :=
  Function.Involutive.toPerm
    (f:=fun z => Function.update z v (z v * Equiv.swap x y)) (by
      intro z
      funext i
      by_cases e : i = v
      · subst i
        simp [mul_assoc]
      · simp [Function.update_of_ne e])

theorem uniform_choice [Fintype V] [DecidableEq V] [Fintype C]
    {G : Net S V} {m : S → Option C} (D : (v : V) → Bool → Menu G m v)
    (f : T → V → C → ℝ) (t : T) (v : V) (b : Bool) :
    mean (fun z : (i : V) → Perm (Menu G m i) => f t v (z v (D v b)).val) =
      listMean G m f t v := by
  letI : Nonempty (Menu G m v) := ⟨D v b⟩
  refine projection_mean (fun z : (i : V) → Perm (Menu G m i) => z v (D v b))
    (fun c => f t v c.val) (fun z => z v) (fun a =>
      ⟨permuteChoices v (D v b) a,fun z => ?_⟩)
  simp [permuteChoices,Function.Involutive.toPerm]

end Response.Regular.Twin
