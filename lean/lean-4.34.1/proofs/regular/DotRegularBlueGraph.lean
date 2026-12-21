module

public import DotRegularBlueSwitch
public import Response.Regular.Uniform
@[expose] public section

/-! The actual planted two-port augmentation keeps the vertex label
at each socket. The high pairing is simple whenever both colours
are simple separately and there is no red-blue collision. -/
open Equiv SimpleGraph
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter.Blue

variable {n d D : ℕ}

def blueGraph (P : Pairing n) (noLoop : ∀ x, (mate P x).1 ≠ x.1) :
    SimpleGraph (Fin n) where
  Adj v w := ∃ i : Bool, (mate P (v,i)).1 = w
  symm := by
    constructor
    intro v w h
    obtain ⟨i,hi⟩ := h
    let p := mate P (v,i)
    have H : (w,p.2) = p := Prod.ext hi.symm rfl
    exact ⟨p.2,by rw [H]; exact congrArg Prod.fst (mate_mate P (v,i))⟩
  loopless := by
    constructor
    intro v
    rintro ⟨i,hi⟩
    exact noLoop (v,i) hi

def join (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    (F : socket n d → socket n d) (P : Pairing n) (x : socket n D) : socket n D :=
  match e x.1 x.2 with
  | .inl i =>
    let y := F (x.1,i)
    (y.1,(e y.1).symm (.inl y.2))
  | .inr j =>
    let y := mate P (x.1,j)
    (y.1,(e y.1).symm (.inr y.2))

theorem join_red (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    (F : socket n d → socket n d) (P : Pairing n)
    {v : Fin n} {i : Fin D} {r : Fin d} (h : e v i = .inl r) :
    join e F P (v,i) = ((F (v,r)).1,(e (F (v,r)).1).symm (.inl (F (v,r)).2)) := by
  simp [join,h]

theorem join_blue (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    (F : socket n d → socket n d) (P : Pairing n)
    {v : Fin n} {i : Fin D} {b : Bool} (h : e v i = .inr b) :
    join e F P (v,i) = ((mate P (v,b)).1,(e (mate P (v,b)).1).symm (.inr (mate P (v,b)).2)) := by
  simp [join,h]

theorem join_involutive (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    (F : socket n d → socket n d) (P : Pairing n) (hF : Function.Involutive F) :
    Function.Involutive (join e F P) := by
  rintro ⟨v,i⟩
  cases h : e v i with
  | inl r =>
    rw [join_red e F P h,join_red e F P ((e _).apply_symm_apply _)]
    have E : F ((F (v,r)).1,(F (v,r)).2) = (v,r) := hF (v,r)
    rw [E]
    exact Prod.ext rfl (by rw [← h]; exact (e v).symm_apply_apply i)
  | inr b =>
    rw [join_blue e F P h,join_blue e F P ((e _).apply_symm_apply _)]
    have E : mate P ((mate P (v,b)).1,(mate P (v,b)).2) = (v,b) := mate_mate P _
    rw [E]
    exact Prod.ext rfl (by rw [← h]; exact (e v).symm_apply_apply i)

theorem blue_no_repeat {G : SimpleGraph (Fin n)} (P : Pairing n)
    (clear : ∀ x, ¬ clash G.Adj P x) (v : Fin n) :
    Function.Injective fun b => (mate P (v,b)).1 := by
  rintro (_|_) (_|_) h
  · rfl
  · exact False.elim (clear (v,false) (.inr (.inr h.symm)))
  · exact False.elim (clear (v,true) (.inr (.inr h.symm)))
  · rfl

theorem join_realizes {G : SimpleGraph (Fin n)} (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    {F : socket n d → socket n d} (hF : realizes G F) (P : Pairing n)
    (clear : ∀ x, ¬ clash G.Adj P x) :
    realizes (G ⊔ blueGraph P (fun x h => clear x (.inl h.symm))) (join e F P) := by
  refine ⟨join_involutive e F P hF.1,?_,?_⟩
  · intro v i j eq
    change (join e F P (v,i)).1 = (join e F P (v,j)).1 at eq
    apply (e v).injective
    cases hi : e v i with
    | inl r =>
      rw [join_red e F P hi] at eq
      cases hj : e v j with
      | inl s =>
        rw [join_red e F P hj] at eq
        exact congrArg Sum.inl (hF.2.1 v eq)
      | inr b =>
        rw [join_blue e F P hj] at eq
        exact False.elim (clear (v,b) (.inr (.inl ((hF.2.2 _ _).mpr ⟨r,eq⟩))))
    | inr b =>
      rw [join_blue e F P hi] at eq
      cases hj : e v j with
      | inl r =>
        rw [join_red e F P hj] at eq
        exact False.elim (clear (v,b) (.inr (.inl ((hF.2.2 _ _).mpr ⟨r,eq.symm⟩))))
      | inr c =>
        rw [join_blue e F P hj] at eq
        exact congrArg Sum.inr (blue_no_repeat P clear v eq)
  · intro v w
    change (G.Adj v w ∨ ∃ i : Bool, (mate P (v,i)).1 = w) ↔ _
    constructor
    · rintro (red | ⟨b,hb⟩)
      · obtain ⟨r,hr⟩ := (hF.2.2 v w).mp red
        exact ⟨(e v).symm (.inl r),by rw [join_red e F P ((e v).apply_symm_apply _),hr]⟩
      · exact ⟨(e v).symm (.inr b),by rw [join_blue e F P ((e v).apply_symm_apply _),hb]⟩
    · rintro ⟨i,hi⟩
      cases g : e v i with
      | inl r =>
        rw [join_red e F P g] at hi
        exact .inl ((hF.2.2 _ _).mpr ⟨r,hi⟩)
      | inr b =>
        rw [join_blue e F P g] at hi
        exact .inr ⟨b,hi⟩

theorem join_bad {G : SimpleGraph (Fin n)} (e : Fin n → (Fin D ≃ Fin d ⊕ Bool))
    {F : socket n d → socket n d} (hF : realizes G F) (P : Pairing n)
    (clear : ∀ x, ¬ clash G.Adj P x) {k : ℕ} (bad : ¬ G.Colorable k) :
    ∃ H, realizes H (join e F P) ∧ ¬ H.Colorable k := by
  refine ⟨_,join_realizes e hF P clear,?_⟩
  exact fun h => bad (h.mono_left le_sup_left)

#print axioms join_bad
end Response.Regular.DotOuter.Blue
