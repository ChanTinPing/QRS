module

public import CriticalQueryTrueResidualForestChordRootDensity
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Coordinate equivalence without injectivity or nonedge constraints:
it applies to exploratory homomorphism counts, before induction correction. -/
def forest_labeling_positions_equiv :
    (t : ForestShape) → ForestLabeling X t ≃ (ForestPosition t→X)
  | .nil =>
    { toFun := fun _ x=>nomatch x
      invFun := fun _=>PUnit.unit
      left_inv := by intro a; cases a; rfl
      right_inv := by intro f; funext x; exact nomatch x }
  | .cons c s =>
    let ec : ForestLabeling X c ≃ (ForestPosition c→X) := forest_labeling_positions_equiv c
    let es : ForestLabeling X s ≃ (ForestPosition s→X) := forest_labeling_positions_equiv s
    { toFun := fun (a,b,d) q=>match q with
        | .inl _ => a
        | .inr (.inl x) => ec b x
        | .inr (.inr x) => es d x
      invFun := fun f=>(f (Sum.inl ()),ec.symm (fun x=>f (.inr (.inl x))),
        es.symm (fun x=>f (.inr (.inr x))))
      left_inv := by rintro ⟨a,b,d⟩; simp only [Equiv.symm_apply_apply]; rfl
      right_inv := by
        intro f
        funext x
        rcases x with ⟨⟩|(x|x)
        · rfl
        · exact congrFun (ec.apply_symm_apply _) x
        · exact congrFun (es.apply_symm_apply _) x }

theorem forest_labeling_positions_apply (t : ForestShape) (a : ForestLabeling X t)
    (x : ForestPosition t) : forest_labeling_positions_equiv t a x = forestPosLabel t a x := by
  induction t with
  | nil => exact nomatch x
  | cons c s hc hs =>
    rcases a with ⟨a,b,d⟩
    rcases x with u|(x|x)
    · rfl
    · exact hc b x
    · exact hs d x

theorem forest_hom_labeling_position_iff (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (a : ForestLabeling X t) :
    a∈forestLabelings H G t p ↔
      (∀ i,forestPosLabel t a i∈H) ∧
      (∀ i j,forestPosAdj t i j →G.Adj (forestPosLabel t a i) (forestPosLabel t a j)) ∧
      (∀ i,forestPosRoot t i → p.elim True (fun x=>G.Adj x (forestPosLabel t a i))) := by
  classical
  induction t generalizing p with
  | nil =>
    cases a
    apply iff_of_true (Finset.mem_singleton_self _)
    refine ⟨?_,?_,?_⟩ <;> intro i <;> exact nomatch i
  | cons c s hc hs =>
    rcases a with ⟨x,b,d⟩
    erw [forest_labelings_mem_cons,hc,hs]
    constructor
    · rintro ⟨hx,⟨hb,he,hr⟩,⟨hd,hf,hq⟩⟩
      obtain ⟨hx0,hxp⟩ := mem_filter.mp hx
      refine ⟨?_,?_,?_⟩
      · rintro (u|(i|i))
        · exact hx0
        · exact hb i
        · exact hd i
      · rintro (u|(i|i)) (v|(j|j)) hij
        · exact False.elim hij
        · exact hr j hij
        · exact False.elim hij
        · exact (hr i hij).symm
        · exact he i j hij
        · exact False.elim hij
        · exact False.elim hij
        · exact False.elim hij
        · exact hf i j hij
      · rintro (u|(i|i)) hi
        · exact hxp
        · exact False.elim hi
        · exact hq i hi
    · rintro ⟨hv,he,hr⟩
      clear hc hs
      exact ⟨mem_filter.mpr ⟨hv (.inl ()),hr (.inl ()) trivial⟩,
        ⟨fun i=>hv (.inr (.inl i)),fun i j h=>he (.inr (.inl i)) (.inr (.inl j)) h,
          fun i h=>he (.inl ()) (.inr (.inl i)) h⟩,
        ⟨fun i=>hv (.inr (.inr i)),fun i j h=>he (.inr (.inr i)) (.inr (.inr j)) h,
          fun i h=>hr (.inr (.inr i)) h⟩⟩


/-- Re-rooting a component by any adjacency-preserving relabeling leaves
all marked marginal counts unchanged, with the mark transported literally. -/
theorem forest_hom_reroot_count [DecidableEq X] (H : Finset X) (G : SimpleGraph X)
    (t s : ForestShape) (E : ForestPosition t ≃ ForestPosition s)
    (hE : ∀ i j, forestPosAdj t i j ↔ forestPosAdj s (E i) (E j))
    (i : ForestPosition t) (x : X) :
    ((forestLabelings H G t none).filter (fun a=>forestPosLabel t a i=x)).card =
    ((forestLabelings H G s none).filter (fun a=>forestPosLabel s a (E i)=x)).card := by
  classical
  let C := forest_labeling_positions_equiv (X:=X) t
  let D := forest_labeling_positions_equiv (X:=X) s
  let T (a : ForestLabeling X t) : ForestLabeling X s := D.symm (fun j=>C a (E.symm j))
  let S (b : ForestLabeling X s) : ForestLabeling X t := C.symm (fun i=>D b (E i))
  have hT : ∀ a j,forestPosLabel s (T a) j=forestPosLabel t a (E.symm j) := by
    intro a j
    rw [←forest_labeling_positions_apply,←forest_labeling_positions_apply]
    exact congrFun (D.apply_symm_apply _) j
  have hS : ∀ b j,forestPosLabel t (S b) j=forestPosLabel s b (E j) := by
    intro b j
    rw [←forest_labeling_positions_apply,←forest_labeling_positions_apply]
    exact congrFun (C.apply_symm_apply _) j
  have hTS : ∀ b,T (S b)=b := by
    intro b
    apply D.injective
    funext j
    change forest_labeling_positions_equiv s (T (S b)) j=forest_labeling_positions_equiv s b j
    simp only [forest_labeling_positions_apply,hT,hS,Equiv.apply_symm_apply]
  have hST : ∀ a,S (T a)=a := by
    intro a
    apply C.injective
    funext j
    change forest_labeling_positions_equiv t (S (T a)) j=forest_labeling_positions_equiv t a j
    simp only [forest_labeling_positions_apply,hT,hS,Equiv.symm_apply_apply]
  apply card_bij (fun a _=>T a)
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    obtain ⟨hu,hg,_⟩ := (forest_hom_labeling_position_iff H G t none a).mp hm
    apply mem_filter.mpr
    refine ⟨(forest_hom_labeling_position_iff H G s none (T a)).mpr ⟨?_,?_,fun _ _=>trivial⟩,?_⟩
    · intro j
      rw [hT]
      exact hu _
    · intro j k h
      simp only [hT]
      apply hg
      apply (hE _ _).mpr
      simpa only [Equiv.apply_symm_apply] using h
    · simpa only [hT,Equiv.symm_apply_apply] using he
  · intro a _ b _ h
    simpa only [hST] using congrArg S h
  · intro b hb
    obtain ⟨hm,he⟩ := mem_filter.mp hb
    obtain ⟨hu,hg,_⟩ := (forest_hom_labeling_position_iff H G s none b).mp hm
    refine ⟨S b,mem_filter.mpr ⟨(forest_hom_labeling_position_iff H G t none (S b)).mpr
      ⟨?_,?_,fun _ _=>trivial⟩,?_⟩,hTS b⟩
    · intro j
      rw [hS]
      exact hu _
    · intro j k h
      simp only [hS]
      exact hg _ _ ((hE j k).mp h)
    · rw [hS]
      exact he

end
end JSP960.CriticalQuery.FixedSample
