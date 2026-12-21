module

public import BookJointSurvivalStreamLengths
@[expose] public section

/-! The complete numerical codebook for a fixed birth count includes the
plane shape, the exact vertex stream, exceptional corners selected from
the already listed labels, and the bounded root/mark reference streams. -/

namespace JSP960.BookJointSurvival

def boundedListCode {α : Type*} {k : ℕ} (v : {xs : List α // xs.length ≤ k}) :
    Fin k → Option α := fun i => v.val[i.val]?

theorem boundedListCode_inj {α : Type*} {k : ℕ} :
    Function.Injective (boundedListCode (α := α) (k := k)) := by
  intro x y h
  apply Subtype.ext
  apply List.ext_getElem?
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i,hi⟩
  · have hx := x.property
    have hy := y.property
    simp only [List.getElem?_eq_none_iff.mpr (show x.val.length ≤ i by omega),
      List.getElem?_eq_none_iff.mpr (show y.val.length ≤ i by omega)]

def readBoundedList {α : Type*} {k : ℕ} (f : Fin k → Option α) : List α :=
  (List.ofFn f).filterMap id

theorem readBoundedList_code {α : Type*} {k : ℕ} (xs : List α) (h : xs.length ≤ k) :
    readBoundedList (boundedListCode ⟨xs,h⟩) = xs := by
  unfold readBoundedList
  have readAux (l : List α) (m : ℕ) (hm : l.length ≤ m) :
      (List.ofFn (fun i : Fin m => l[i.val]?)).filterMap id = l := by
    induction m generalizing l with
    | zero => have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
              simp [hl]
    | succ m ih =>
      cases l with
      | nil => simp [List.ofFn_const]
      | cons a l =>
        have hl : l.length ≤ m := by simpa using hm
        rw [List.ofFn_succ]
        simp only [Fin.val_zero,List.getElem?_cons_zero,List.filterMap_cons,id_eq,
          Fin.val_succ,List.getElem?_cons_succ]
        exact congrArg (List.cons a) (ih l hl)
  exact readAux xs k h

def shortPlaneCode {w : ℕ} (F : {T : PlaneForest // T.size ≤ w}) : Fin (2*w) → Option Bool :=
  boundedListCode ⟨F.val.shapeCode,by rw [F.val.shapeCode_length]; omega⟩

theorem shortPlaneCode_inj {w : ℕ} : Function.Injective (shortPlaneCode (w := w)) := by
  intro x y h
  apply Subtype.ext
  apply shapeCode_injective
  exact congrArg Subtype.val (boundedListCode_inj h)

def readShortPlane {w : ℕ} (f : Fin (2*w) → Option Bool) : PlaneForest :=
  (parseForest w (readBoundedList f)).1

theorem readShortPlane_code {w : ℕ} (F : PlaneForest) (h : F.size ≤ w) :
    readShortPlane (shortPlaneCode ⟨F,h⟩) = F := by
  unfold readShortPlane shortPlaneCode
  rw [readBoundedList_code]
  exact congrArg Prod.fst (by simpa using parseForest_code F w [] h (by simp))

def exactListCode {α : Type*} {k : ℕ} (v : {xs : List α // xs.length = k}) : Fin k → α :=
  fun i => v.val.get (Fin.cast v.property.symm i)

theorem readExactList_code {α : Type*} {k : ℕ} (xs : List α) (h : xs.length = k) :
    List.ofFn (exactListCode ⟨xs,h⟩) = xs := by
  subst k
  exact List.ofFn_get xs

abbrev NumericShapeCode (n r b j c : ℕ) :=
  (Fin (2*(3*b+c*j)) → Option Bool) ×
  (Fin b → Fin n) ×
  (Fin (3*b+c*j) → Option Bool) ×
  (Fin (c*j) → Option (Fin (r+j))) ×
  (Fin (2*j) → Fin (2*r+b)) ×
  (Fin (c*j) → Option (Fin (r+2*b+j)))

theorem numeric_shape_code_card (n r b j c : ℕ) :
    Fintype.card (NumericShapeCode n r b j c) =
      27^(3*b+c*j) * n^b * (r+j+1)^(c*j) * (2*r+b)^(2*j) * (r+2*b+j+1)^(c*j) := by
  simp only [NumericShapeCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_option,
    Fintype.card_bool]
  rw [show (2 : ℕ)+1=3 by decide,pow_mul,show (3 : ℕ)^2 = 9 by decide,
    show (27 : ℕ) = 9*3 by decide,mul_pow]
  ring

/-- No original logical transcript, depth permutation, or arbitrary
parent index is part of the code book. Combinatorial coverage is the
separate statement that the deterministic proof decoder is defined on
every genuine retained packet. -/
theorem finite_numeric_shape_upper {X : Type*} [Fintype X] {n r b j c : ℕ}
    (encode : X → NumericShapeCode n r b j c) (h : Function.Injective encode) :
    Fintype.card X ≤
      27^(3*b+c*j) * n^b * (r+j+1)^(c*j) * (2*r+b)^(2*j) * (r+2*b+j+1)^(c*j) :=
  (Fintype.card_le_of_injective _ h).trans_eq (numeric_shape_code_card n r b j c)

end JSP960.BookJointSurvival
