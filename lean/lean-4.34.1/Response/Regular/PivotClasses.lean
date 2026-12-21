module

public import Response.Regular.PivotOrbits
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] {τ : A → A}

theorem even_fixed (inv : Function.Involutive τ) (w : I × Bool → A)
    (sym : ∀ a, histogram w a = histogram w (τ a))
    (z : A) (only : ∀ a, τ a = a → a ≠ z → histogram w a = 0)
    (a : A) (ha : τ a = a) : Even (histogram w a) := by
  by_cases ne : a = z
  case neg => rw [only a ha ne]; exact ⟨0,rfl⟩
  subst a
  let e := Fintype.equivFin A
  let t (i : A) := if e i < e (τ i) then histogram w i else 0
  have split (i : A) :
      histogram w i = t i + t (τ i) + if i = z then histogram w z else 0 := by
    by_cases h : i = z
    · subst i
      simp [t,ha]
    by_cases g : τ i = i
    · simp [t,g,h,only i g h]
    have q : e (τ i) ≠ e i := mt (fun u => e.injective u) g
    simp only [t,inv i,h,↓reduceIte,← sym i]
    rcases lt_or_gt_of_ne q with l|l <;> simp [l,l.not_gt]
  have sum := sum_congr (s₁:=(univ : Finset A)) rfl (fun i _ => split i)
  have pe : ∑ a, t (τ a) = ∑ a, t a := Equiv.sum_comp inv.toPerm t
  rw [Profile.total,Fintype.card_prod,Fintype.card_bool,sum_add_distrib,sum_add_distrib,
    pe,sum_ite_eq',ite_eq_left (mem_univ _)] at sum
  exact ⟨Fintype.card I - ∑ a, t a,by omega⟩

def cls (τ : A → A) (a : A) : Finset A := {a,τ a}

def label (τ : A → A) (a : A) : Set.range (cls τ) := ⟨cls τ a,a,rfl⟩

omit [Fintype A] in
theorem label_iff (inv : Function.Involutive τ) (a b : A) :
    label τ b = label τ a ↔ b = a ∨ b = τ a := by
  constructor
  · intro h
    have eq : cls τ b = cls τ a := congrArg Subtype.val h
    have mem : b ∈ cls τ b := by simp [cls]
    simpa [cls] using (eq ▸ mem : b ∈ cls τ a)
  · rintro (rfl|rfl)
    · rfl
    · exact Subtype.ext (by change cls τ (τ a) = cls τ a; simp [cls,inv a,pair_comm])

omit [Fintype A] in
theorem label_onto (τ : A → A) : Function.Surjective (label τ) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

theorem label_size (inv : Function.Involutive τ) (a : A) :
    histogram (label τ) (label τ a) = if a = τ a then 1 else 2 := by
  rw [histogram,Fintype.card_subtype]
  have h : univ.filter (fun b => label τ b = label τ a) = {a,τ a} := by
    ext b; simp [label_iff inv]
  rw [h]
  split
  next e => simp [← e]
  next e => exact card_pair e

end Response.Regular.Pivot
