module

public import Response.Regular.PivotOrbits
@[expose] public section

open Finset Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Pivot
variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A] {τ : A → A}

theorem realize (t : A → ℕ) (size : ∑ a, t a = Fintype.card I) :
    ∃ v : I → A, histogram v = t := by
  let e : (Σ a, Fin (t a)) ≃ I := Fintype.equivOfCardEq (by simpa using size)
  let v := fun i => (e.symm i).1
  refine ⟨v,?_⟩
  funext a
  let f : Fin (t a) → {i // v i = a} := fun j => ⟨e ⟨a,j⟩,by simp [v]⟩
  have b : Function.Bijective f := by
    constructor
    · intro i j h
      have q : e ⟨a,i⟩ = e ⟨a,j⟩ := congrArg Subtype.val h
      simpa using e.injective q
    · rintro ⟨i,h⟩
      change (e.symm i).1 = a at h
      subst a
      exact ⟨(e.symm i).2,Subtype.ext (e.apply_symm_apply i)⟩
  exact (Fintype.card_congr (Equiv.ofBijective f b).symm).trans (Fintype.card_fin _)

theorem realize_pairs (inv : Function.Involutive τ) (w : I × Bool → A)
    (sym : ∀ a, histogram w a = histogram w (τ a))
    (even : ∀ a, τ a = a → Even (histogram w a)) :
    ∃ v : I → A, histogram w = histogram (dup τ v) := by
  let e := Fintype.equivFin A
  let t (a : A) := if a = τ a then histogram w a/2 else if e a < e (τ a) then histogram w a else 0
  have split (a : A) : t a + t (τ a) = histogram w a := by
    by_cases h : a = τ a
    · obtain ⟨r,hr⟩ := even a h.symm
      rw [← h]
      simp only [t,← h,↓reduceIte]
      omega
    · have h' : e a ≠ e (τ a) := mt (fun u => e.injective u) h
      simp only [t,inv a,h,Ne.symm h,↓reduceIte,← sym a]
      rcases lt_or_gt_of_ne h' with l|l <;> simp [l,l.not_gt]
  have sum : ∑ a, (t a + t (τ a)) = Fintype.card I*2 := by
    simp only [split,Profile.total,Fintype.card_prod,Fintype.card_bool]
  have pe : ∑ a, t (τ a) = ∑ a, t a := Equiv.sum_comp inv.toPerm t
  rw [sum_add_distrib,pe] at sum
  obtain ⟨v,hv⟩ := realize (I:=I) t (by omega)
  exact ⟨v,funext fun a => by rw [dup_hist τ inv,hv,split]⟩

end Response.Regular.Pivot
