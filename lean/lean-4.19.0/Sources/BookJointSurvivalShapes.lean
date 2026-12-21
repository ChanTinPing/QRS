module

public import Mathlib.Tactic
@[expose] public section

/-! Plane forest shape entropy and short label-reference dictionaries. -/

namespace JSP960.BookJointSurvival

/-- One rooted plane tree and its next sibling share the same grammar. -/
inductive PlaneForest
  | nil
  | cons (children siblings : PlaneForest)

def PlaneForest.size : PlaneForest → ℕ
  | .nil => 0
  | .cons c s => c.size + s.size + 1

def PlaneForest.shapeCode : PlaneForest → List Bool
  | .nil => []
  | .cons c s => true :: (c.shapeCode ++ false :: s.shapeCode)

theorem PlaneForest.shapeCode_length (f : PlaneForest) :
    f.shapeCode.length = 2*f.size := by
  induction f with
  | nil => rfl
  | cons c s hc hs => simp only [PlaneForest.shapeCode,PlaneForest.size,List.length_cons,
      List.length_append,hc,hs]; omega

def parseForest : ℕ → List Bool → PlaneForest × List Bool
  | 0, xs => (.nil,xs)
  | fuel+1, xs =>
    match xs with
    | true :: ys =>
      let (c,rest) := parseForest fuel ys
      match rest with
      | false :: zs =>
        let (s,rest') := parseForest fuel zs
        (.cons c s,rest')
      | _ => (.nil,xs)
    | _ => (.nil,xs)

theorem parseForest_code (f : PlaneForest) (fuel : ℕ) (rest : List Bool)
    (hf : f.size ≤ fuel) (hr : rest.head? ≠ some true) :
    parseForest fuel (f.shapeCode ++ rest) = (f,rest) := by
  induction f generalizing fuel rest with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ k =>
      cases rest with
      | nil => rfl
      | cons a as =>
        cases a
        · rfl
        · exact False.elim (hr rfl)
  | cons c s ihc ihs =>
    have hf' : c.size+s.size+1 ≤ fuel := hf
    cases fuel with
    | zero => omega
    | succ k =>
      have hc : c.size ≤ k := by omega
      have hs : s.size ≤ k := by omega
      simp only [PlaneForest.shapeCode,List.cons_append,List.append_assoc,parseForest]
      rw [ihc k (false :: (s.shapeCode ++ rest)) hc (by simp)]
      change (c.cons (parseForest k (s.shapeCode ++ rest)).1,(parseForest k (s.shapeCode ++ rest)).2) = _
      rw [ihs k rest hs hr]

theorem shapeCode_injective : Function.Injective PlaneForest.shapeCode := by
  intro f g h
  have hF : f.size = g.size := by
    have hL := congrArg List.length h
    rw [PlaneForest.shapeCode_length,PlaneForest.shapeCode_length] at hL
    omega
  have hf := parseForest_code f f.size [] (le_refl _) (by simp)
  have hg := parseForest_code g f.size [] hF.ge (by simp)
  rw [h] at hf
  exact congrArg Prod.fst (hf.symm.trans hg)

def shapeCoordinate {m : ℕ} (f : {f : PlaneForest // f.size = m}) :
    Fin (2*m) → Bool := fun j =>
  f.val.shapeCode.get (Fin.cast (f.val.shapeCode_length.trans (congrArg (2*·) f.property)).symm j)

theorem shapeCoordinate_injective {m : ℕ} :
    Function.Injective (shapeCoordinate (m := m)) := by
  intro f g h
  apply Subtype.ext
  apply shapeCode_injective
  have reproduce (a : {f : PlaneForest // f.size = m}) :
      List.ofFn (shapeCoordinate a) = a.val.shapeCode := by
    have transport (l : List Bool) (n : ℕ) (hL : l.length = n) :
        List.ofFn (fun j : Fin n => l.get (Fin.cast hL.symm j)) = l := by
      subst n
      exact List.ofFn_get l
    exact transport _ _ (a.val.shapeCode_length.trans (congrArg (2*·) a.property))
  rw [← reproduce f,← reproduce g,h]

/-- The shape code has length 2m, while a dictionary entry references
one of the preexisting labels, births or exceptional positions. -/
theorem shape_and_reference_card_le {S : Type*} [Fintype S] {m b a : ℕ}
    (shape : S → {f : PlaneForest // f.size = m})
    (ref : S → Fin b → Fin a)
    (h : Function.Injective (fun s => (shape s,ref s))) :
    Fintype.card S ≤ 4^m*a^b := by
  have hInj : Function.Injective (fun s => (shapeCoordinate (shape s),ref s)) := by
    intro s t he
    apply h
    have hs : shapeCoordinate (shape s) = shapeCoordinate (shape t) := congrArg Prod.fst he
    have hr : ref s = ref t := congrArg Prod.snd he
    exact Prod.ext (shapeCoordinate_injective hs) hr
  have hc := Fintype.card_le_of_injective _ hInj
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_mul,
    show (2 : ℕ)^2 = 4 by decide] using hc

end JSP960.BookJointSurvival

