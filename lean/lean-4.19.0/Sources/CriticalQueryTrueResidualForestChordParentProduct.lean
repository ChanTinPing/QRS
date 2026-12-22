module

public import CriticalQueryTrueResidualForestChordForestSplit
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

def forestPosParent : (t : ForestShape)→ForestPosition t→Option (ForestPosition t)
  | .nil, i => nomatch i
  | .cons _ _, .inl _ => none
  | .cons c _, .inr (.inl i) => some ((forestPosParent c i).elim (.inl ()) (fun j=>.inr (.inl j)))
  | .cons _ s, .inr (.inr i) => (forestPosParent s i).map (fun j=>.inr (.inr j))

def forestPosChildShape : (t : ForestShape)→ForestPosition t→ForestShape
  | .nil, i => nomatch i
  | .cons c _, .inl _ => c
  | .cons c _, .inr (.inl i) => forestPosChildShape c i
  | .cons _ s, .inr (.inr i) => forestPosChildShape s i

theorem forest_pos_parent_none_iff (t : ForestShape) (i : ForestPosition t) :
    forestPosParent t i=none ↔ forestPosRoot t i := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · simp [forestPosParent,forestPosRoot]
    · simp [forestPosParent,forestPosRoot]
    · simp only [forestPosParent,forestPosRoot]
      erw [Option.map_eq_none_iff]
      exact hs i

theorem forest_pos_parent_is_edge (t : ForestShape) (i j : ForestPosition t)
    (h : forestPosParent t i=some j) :
    forestPosAdj t i j ∧ forestPosDepth t i=forestPosDepth t j+1 := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · simp [forestPosParent] at h
    · cases he : forestPosParent c i with
      | none =>
        simp only [forestPosParent,he,Option.some.injEq] at h
        subst j
        have rr := (forest_pos_parent_none_iff c i).mp he
        refine ⟨rr,?_⟩
        have depthzero : ∀ t (v : ForestPosition t),forestPosRoot t v → forestPosDepth t v=0 := by
          intro t v
          induction t with
          | nil => exact nomatch v
          | cons a s ha hs =>
            rcases v with u|(v|v)
            · intro h; rfl
            · exact False.elim
            · exact hs v
        exact congrArg (·+1) (depthzero c i rr)
      | some j' =>
        simp only [forestPosParent,he,Option.some.injEq] at h
        subst j
        obtain ⟨he,hd⟩ := hc i j' he
        exact ⟨he,congrArg (·+1) hd⟩
    · cases he : forestPosParent s i with
      | none => simp only [forestPosParent,he] at h; contradiction
      | some j' =>
        change (forestPosParent s i).map (fun j=>Sum.inr (Sum.inr j))=some j at h
        rw [he] at h
        change some (Sum.inr (Sum.inr j'))=some j at h
        have hh := Option.some.inj h
        clear h
        subst j
        exact hs i j' he

theorem forest_pos_parent_child_root (c s : ForestShape) (i : ForestPosition c) (u : Unit) :
    forestPosParent (.cons c s) (.inr (.inl i))=some (.inl u) ↔ forestPosRoot c i := by
  cases u
  change some ((forestPosParent c i).elim (.inl ()) (fun j=>.inr (.inl j)))=some ((.inl ()) : ForestPosition (.cons c s)) ↔ _
  rw [←forest_pos_parent_none_iff]
  cases forestPosParent c i <;> simp

theorem forest_pos_parent_child_child (c s : ForestShape) (i j : ForestPosition c) :
    forestPosParent (.cons c s) (.inr (.inl i))=some (.inr (.inl j)) ↔
      forestPosParent c i=some j := by
  change some ((forestPosParent c i).elim (.inl ()) (fun j=>.inr (.inl j)))=some ((.inr (.inl j)) : ForestPosition (.cons c s)) ↔ _
  cases forestPosParent c i <;> simp

theorem forest_pos_parent_sib_sib (c s : ForestShape) (i j : ForestPosition s) :
    forestPosParent (.cons c s) (.inr (.inr i))=some (.inr (.inr j)) ↔
      forestPosParent s i=some j := by
  change (forestPosParent s i).map (fun j=>Sum.inr (Sum.inr j))=some (.inr (.inr j)) ↔ _
  cases forestPosParent s i <;> simp [Option.map]

theorem forest_pos_adj_iff_parent (t : ForestShape) (i j : ForestPosition t) :
    forestPosAdj t i j ↔ forestPosParent t i=some j ∨ forestPosParent t j=some i := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i) <;> rcases j with v|(j|j)
    · simp [forestPosAdj,forestPosParent]
    · change forestPosRoot c j ↔
        (none : Option (ForestPosition (.cons c s)))=some (.inr (.inl j)) ∨
        forestPosParent (.cons c s) (.inr (.inl j))=some (.inl u)
      simp only [forest_pos_parent_child_root,reduceCtorEq,false_or]
    · change False ↔ (none : Option (ForestPosition (.cons c s)))=some ((.inr (.inr j)) : ForestPosition (.cons c s)) ∨
        (forestPosParent s j).map (fun z=>Sum.inr (Sum.inr z))=some (.inl u)
      cases forestPosParent s j <;> simp [Option.map]
    · change forestPosRoot c i ↔
        forestPosParent (.cons c s) (.inr (.inl i))=some (.inl v) ∨ (none : Option (ForestPosition (.cons c s)))=some (.inr (.inl i))
      simp only [forest_pos_parent_child_root,reduceCtorEq,or_false]
    · simp only [forestPosAdj,forest_pos_parent_child_child]
      exact hc i j
    · change False ↔ some ((forestPosParent c i).elim (.inl ()) (fun z=>.inr (.inl z)))=some ((.inr (.inr j)) : ForestPosition (.cons c s)) ∨
        (forestPosParent s j).map (fun z=>Sum.inr (Sum.inr z))=some (.inr (.inl i))
      cases forestPosParent c i <;> cases forestPosParent s j <;> simp [Option.map]
    · change False ↔ (forestPosParent s i).map (fun z=>Sum.inr (Sum.inr z))=some (.inl v) ∨
        (none : Option (ForestPosition (.cons c s)))=some ((.inr (.inr i)) : ForestPosition (.cons c s))
      cases forestPosParent s i <;> simp [Option.map]
    · change False ↔ (forestPosParent s i).map (fun z=>Sum.inr (Sum.inr z))=some (.inr (.inl j)) ∨
        some ((forestPosParent c j).elim (.inl ()) (fun z=>.inr (.inl z)))=some ((.inr (.inr i)) : ForestPosition (.cons c s))
      cases forestPosParent s i <;> cases forestPosParent c j <;> simp [Option.map]
    · simp only [forestPosAdj,forest_pos_parent_sib_sib]
      exact hs i j

variable {X : Type*} [DecidableEq X]

def forestPosParentLabel (t : ForestShape) (a : ForestLabeling X t) (p : Option X)
    (i : ForestPosition t) : Option X :=
  (forestPosParent t i).elim p (fun j=>some (forestPosLabel t a j))

/-- The full typed hom land is a product with one factor per coordinate.
A factor's only label arguments are its own vertex and its true parent. -/
theorem forest_hom_factor_positions (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (a : ForestLabeling X t) :
    forestHomFactorWeight H G t p a =
      ∏ i : ForestPosition t,
        forestRawMarkRow H G (forestPosChildShape t i) (forestPosParentLabel t a p i) (forestPosLabel t a i) := by
  classical
  induction t generalizing p with
  | nil =>
    have : IsEmpty (ForestPosition .nil) := ⟨fun i=>nomatch i⟩
    rw [forestHomFactorWeight,Fintype.prod_empty]
  | cons c s hc hs =>
    rcases a with ⟨x,a,b⟩
    rw [forestHomFactorWeight,hc,hs]
    change _ = ∏ i : Unit ⊕ (ForestPosition c ⊕ ForestPosition s),
      forestRawMarkRow H G (forestPosChildShape (.cons c s) i)
        (forestPosParentLabel (.cons c s) (x,a,b) p i) (forestPosLabel (.cons c s) (x,a,b) i)
    rw [Fintype.prod_sum_type,Fintype.prod_sum_type,mul_assoc]
    have hUnit : (∏ i : Unit, forestRawMarkRow H G (forestPosChildShape (.cons c s) (.inl i))
        (forestPosParentLabel (.cons c s) (x,a,b) p (.inl i)) (forestPosLabel (.cons c s) (x,a,b) (.inl i))) =
        forestRawMarkRow H G c p x := by
      rw [Fintype.prod_unique]
      rfl
    rw [hUnit]
    congr 1
    congr 1
    · apply prod_congr rfl
      intro i hi
      have he : forestPosParentLabel (.cons c s) (x,a,b) p (.inr (.inl i)) =
          forestPosParentLabel c a (some x) i := by
        change (some ((forestPosParent c i).elim (.inl ()) (fun j=>.inr (.inl j)))).elim p
            (fun j : ForestPosition (.cons c s)=>some (forestPosLabel (.cons c s) (x,a,b) j)) =
          (forestPosParent c i).elim (some x) (fun j=>some (forestPosLabel c a j))
        cases forestPosParent c i <;> rfl
      rw [he]
      rfl
    · apply prod_congr rfl
      intro i hi
      have he : forestPosParentLabel (.cons c s) (x,a,b) p (.inr (.inr i)) =
          forestPosParentLabel s b p i := by
        change ((forestPosParent s i).map (fun j=>Sum.inr (Sum.inr j))).elim p
            (fun j : ForestPosition (.cons c s)=>some (forestPosLabel (.cons c s) (x,a,b) j)) =
          (forestPosParent s i).elim p (fun j=>some (forestPosLabel s b j))
        cases forestPosParent s i <;> rfl
      rw [he]
      rfl

def forestCoordinateFactor (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (f : ForestPosition t→X) (i : ForestPosition t) : ℝ :=
  forestRawMarkRow H G (forestPosChildShape t i)
    ((forestPosParent t i).elim p (fun j=>some (f j))) (f i)

theorem forest_coordinate_hom_exact (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (a : ForestLabeling X t) :
    (∏ i : ForestPosition t,forestCoordinateFactor H G t p (forestPosLabel t a) i)=
      if a∈forestLabelings H G t p then 1/((forestLabelings H G t p).card:ℝ) else 0 := by
  exact (forest_hom_factor_positions H G t p a).symm.trans (forest_hom_factor_exact H G t p a)

theorem forest_raw_mark_row_sum (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (c : ForestShape) (p : Option X) (hp : (forestAllowed H G p).Nonempty) :
    ∑ z∈H,forestRawMarkRow H G c p z=1 := by
  classical
  let A := forestAllowed H G p
  have hsub : A ⊆ H := fun z hz=>(mem_filter.mp hz).1
  have he : (∑ z∈A,forestRawMarkRow H G c p z)=∑ z∈H,forestRawMarkRow H G c p z :=
    sum_subset hsub (fun z _ hz=>forest_raw_mark_row_zero H G p c z hz)
  rw [←he]
  unfold forestRawMarkRow
  let f := fun z=>((forestLabelings H G c (some z)).card:ℝ)
  have hh : (∑ z∈A,if z∈A then f z/(∑ x∈A,f x) else 0) = ∑ z∈A,f z/(∑ x∈A,f x) :=
    sum_congr rfl (fun z hz=>ite_eq_left hz)
  rw [hh,←sum_div]
  obtain ⟨z,hz⟩ := hp
  have hpos := forest_labelings_pos_of_allowed H G hH c (some z) (hH z (hsub hz))
  have hz' : 0<f z := by dsimp [f]; exact_mod_cast hpos
  exact div_self (hz'.trans_le (single_le_sum (f:=f) (fun z _=>Nat.cast_nonneg _) hz)).ne'

theorem forest_coordinate_factor_update_off (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (f : ForestPosition t→X)
    (i v : ForestPosition t) (z : X)
    (hi : i≠v) (hp : forestPosParent t i≠some v) :
    forestCoordinateFactor H G t p (Function.update f v z) i=forestCoordinateFactor H G t p f i := by
  classical
  unfold forestCoordinateFactor
  rw [Function.update_of_ne hi]
  congr 1
  cases hj : forestPosParent t i with
  | none => rfl
  | some j =>
    have h : j≠v := fun he=>hp (hj.trans (congrArg some he))
    simp [Function.update_of_ne h]

theorem forest_coordinate_factor_update_self (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (f : ForestPosition t→X) (i : ForestPosition t) (z : X) :
    forestCoordinateFactor H G t p (Function.update f i z) i=
      forestRawMarkRow H G (forestPosChildShape t i) ((forestPosParent t i).elim p (fun j=>some (f j))) z := by
  classical
  have hSelf : forestPosParent t i≠some i := by
    intro h
    have he := (forest_pos_parent_is_edge t i i h).2
    omega
  unfold forestCoordinateFactor
  rw [Function.update_self]
  congr 1
  cases hj : forestPosParent t i with
  | none => rfl
  | some j =>
    have h : j≠i := fun he=>hSelf (hj.trans (congrArg some he))
    simp [Function.update_of_ne h]

/-- Integrating an unmarked leaf in the actual coordinate product removes
exactly its own normalized row; no other host label is replaced. -/
theorem forest_coordinate_eliminate_leaf (H : Finset X) (G : SimpleGraph X)
    (hH : ∀ x∈H,(forestAllowed H G (some x)).Nonempty)
    (t : ForestShape) (p : Option X) (f : ForestPosition t→X) (v : ForestPosition t)
    (S : Finset (ForestPosition t)) (hv : v∈S)
    (hNoChild : ∀ i∈S.erase v,forestPosParent t i≠some v)
    (hp : (forestAllowed H G ((forestPosParent t v).elim p (fun j=>some (f j)))).Nonempty) :
    (∑ z∈H,∏ i∈S,forestCoordinateFactor H G t p (Function.update f v z) i)=
      ∏ i∈S.erase v,forestCoordinateFactor H G t p f i := by
  classical
  let g := ∏ i∈S.erase v,forestCoordinateFactor H G t p f i
  let q := (forestPosParent t v).elim p (fun j=>some (f j))
  have hE : ∀ z, (∏ i∈S,forestCoordinateFactor H G t p (Function.update f v z) i)=
      g * forestRawMarkRow H G (forestPosChildShape t v) q z := by
    intro z
    rw [←Finset.prod_erase_mul _ _ hv,forest_coordinate_factor_update_self]
    congr 1
    exact prod_congr rfl (fun i hi=>forest_coordinate_factor_update_off H G t p f i v z
      (mem_erase.mp hi).1 (hNoChild i hi))
  simp only [hE,←mul_sum,forest_raw_mark_row_sum H G hH _ q hp,mul_one,g]

/-- An unmarked unary coordinate can be integrated out, replacing just
its two adjacent factors by their actual two-step kernel. -/
theorem forest_coordinate_eliminate_unary (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (f : ForestPosition t→X)
    (u v : ForestPosition t) (huv : u≠v)
    (S : Finset (ForestPosition t)) (hu : u∈S) (hv : v∈S)
    (hParent : forestPosParent t u=some v)
    (hNoOther : ∀ i∈(S.erase v).erase u,forestPosParent t i≠some v) :
    (∑ z∈H,∏ i∈S,forestCoordinateFactor H G t p (Function.update f v z) i) =
      (∏ i∈(S.erase v).erase u,forestCoordinateFactor H G t p f i) *
      (∑ z∈H,forestRawMarkRow H G (forestPosChildShape t v)
        ((forestPosParent t v).elim p (fun j=>some (f j))) z *
        forestRawMarkRow H G (forestPosChildShape t u) (some z) (f u)) := by
  classical
  let B := (S.erase v).erase u
  have hu' : u∈S.erase v := mem_erase.mpr ⟨huv,hu⟩
  let W := ∏ i∈B,forestCoordinateFactor H G t p f i
  let q := (forestPosParent t v).elim p (fun j=>some (f j))
  have hE : ∀ z, (∏ i∈S,forestCoordinateFactor H G t p (Function.update f v z) i)=
      W*(forestRawMarkRow H G (forestPosChildShape t v) q z*
        forestRawMarkRow H G (forestPosChildShape t u) (some z) (f u)) := by
    intro z
    rw [←Finset.prod_erase_mul _ _ hv,←Finset.prod_erase_mul _ _ hu',
       forest_coordinate_factor_update_self]
    have hF : forestCoordinateFactor H G t p (Function.update f v z) u =
        forestRawMarkRow H G (forestPosChildShape t u) (some z) (f u) := by
      unfold forestCoordinateFactor
      rw [Function.update_of_ne huv,hParent]
      simp
    rw [hF]
    have hW : (∏ i∈B,forestCoordinateFactor H G t p (Function.update f v z) i)=W :=
      prod_congr rfl (fun i hi=>forest_coordinate_factor_update_off H G t p f i v z
        (mem_erase.mp (mem_erase.mp hi).2).1 (hNoOther i hi))
    change (∏ i∈B,forestCoordinateFactor H G t p (Function.update f v z) i)*_*_ = _
    rw [hW]
    dsimp only [q]
    ring
  simp only [hE,←mul_sum,W,q,B]

end
end JSP960.CriticalQuery.FixedSample

