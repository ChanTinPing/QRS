module

public import CriticalQueryTrueResidualForestChordPhysicalCollision
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def forest_split_first_equiv (c s : ForestShape) :
    ForestLabeling X (.cons c s) ≃ (ForestLabeling X (ForestTop c) × ForestLabeling X s) where
  toFun := fun (x,a,b)=>((x,a,PUnit.unit),b)
  invFun := fun ((x,a,_),b)=>(x,a,b)
  left_inv := by rintro ⟨x,a,b⟩; rfl
  right_inv := by rintro ⟨⟨x,a,⟨⟩⟩,b⟩; rfl

theorem forest_split_first_support (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) (a : ForestLabeling X (.cons c s)) :
    let e := forest_split_first_equiv (X:=X) c s
    a∈forestLabelings H G (.cons c s) p ↔
      (e a).1∈forestLabelings H G (ForestTop c) p ∧ (e a).2∈forestLabelings H G s p := by
  classical
  rcases a with ⟨x,a,b⟩
  change ((x,a,b) : ForestLabeling X (.cons c s))∈forestLabelings H G (.cons c s) p ↔
    ((x,a,PUnit.unit) : ForestLabeling X (ForestTop c))∈forestLabelings H G (ForestTop c) p ∧
      b∈forestLabelings H G s p
  erw [forest_labelings_mem_cons,forest_labelings_mem_cons]
  simp [forestLabelings,and_assoc]
  exact fun _ _ _ => Finset.mem_singleton_self _

/-- Splitting an original forest into its first tree and its siblings is
an exact product even with separate tests in both cells. -/
theorem forest_split_first_count (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X)
    (P : ForestLabeling X (ForestTop c)→Prop) (Q : ForestLabeling X s→Prop) :
    let e := forest_split_first_equiv (X:=X) c s
    ((forestLabelings H G (.cons c s) p).filter (fun a=>P (e a).1 ∧ Q (e a).2)).card =
      ((forestLabelings H G (ForestTop c) p).filter P).card *
      ((forestLabelings H G s p).filter Q).card := by
  classical
  let e := forest_split_first_equiv (X:=X) c s
  let A := (forestLabelings H G (ForestTop c) p).filter P
  let B := (forestLabelings H G s p).filter Q
  have h : (forestLabelings H G (.cons c s) p).filter (fun a=>P (e a).1 ∧ Q (e a).2) =
      (A.product B).map e.symm.toEmbedding := by
    ext a
    have hs := forest_split_first_support H G c s p a
    change a∈forestLabelings H G (.cons c s) p ↔
      (e a).1∈forestLabelings H G (ForestTop c) p ∧ (e a).2∈forestLabelings H G s p at hs
    rw [mem_filter,hs,mem_map]
    change (((e a).1∈forestLabelings H G (ForestTop c) p ∧
      (e a).2∈forestLabelings H G s p) ∧ P (e a).1 ∧ Q (e a).2) ↔
      ∃ z∈A.product B,e.symm z=a
    constructor
    · rintro ⟨⟨ha,hb⟩,hp,hq⟩
      exact ⟨e a,mem_product.mpr ⟨mem_filter.mpr ⟨ha,hp⟩,mem_filter.mpr ⟨hb,hq⟩⟩,e.symm_apply_apply a⟩
    · rintro ⟨z,hz,he⟩
      have hz' : z=e a := by rw [←he,e.apply_symm_apply]
      rw [hz'] at hz
      obtain ⟨ha,hb⟩ := mem_product.mp hz
      exact ⟨⟨(mem_filter.mp ha).1,(mem_filter.mp hb).1⟩,(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
  change _ = A.card*B.card
  rw [h,card_map]
  exact card_product A B

theorem forest_split_first_total (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) :
    (forestLabelings H G (.cons c s) p).card =
      (forestLabelings H G (ForestTop c) p).card*(forestLabelings H G s p).card := by
  simpa using forest_split_first_count H G c s p (fun _=>True) (fun _=>True)

theorem forest_split_first_prob (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X)
    (P : ForestLabeling X (ForestTop c)→Prop) (Q : ForestLabeling X s→Prop) :
    let e := forest_split_first_equiv (X:=X) c s
    (((forestLabelings H G (.cons c s) p).filter (fun a=>P (e a).1 ∧ Q (e a).2)).card:ℝ)/
      ((forestLabelings H G (.cons c s) p).card:ℝ) =
      (((forestLabelings H G (ForestTop c) p).filter P).card:ℝ)/((forestLabelings H G (ForestTop c) p).card:ℝ) *
      ((((forestLabelings H G s p).filter Q).card:ℝ)/((forestLabelings H G s p).card:ℝ)) := by
  dsimp only
  rw [forest_split_first_count,forest_split_first_total,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_comm _ _ _ _

variable [DecidableEq X]

/-- The arbitrary marked marginal in a forest is the marginal inside its
unique component, because the untested factors cancel exactly. -/
theorem forest_split_component_mark (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) (x : X)
    (hC : 0<(forestLabelings H G (ForestTop c) p).card)
    (hS : 0<(forestLabelings H G s p).card) :
    (∀ u : Unit,forestMarkProb H G (.cons c s) p (.inl u) x=
      forestMarkProb H G (ForestTop c) p (.inl u) x) ∧
    (∀ i : ForestPosition c,forestMarkProb H G (.cons c s) p (.inr (.inl i)) x=
      forestMarkProb H G (ForestTop c) p (.inr (.inl i)) x) ∧
    (∀ i : ForestPosition s,forestMarkProb H G (.cons c s) p (.inr (.inr i)) x=
      forestMarkProb H G s p i x) := by
  classical
  let e := forest_split_first_equiv (X:=X) c s
  have hl (i : ForestPosition (ForestTop c)) :
      (((forestLabelings H G (.cons c s) p).filter (fun a=>forestPosLabel (ForestTop c) (e a).1 i=x)).card:ℝ)/
        ((forestLabelings H G (.cons c s) p).card:ℝ) = forestMarkProb H G (ForestTop c) p i x := by
    have hh := forest_split_first_prob H G c s p (fun a=>forestPosLabel (ForestTop c) a i=x) (fun _=>True)
    have hS' : ((forestLabelings H G s p).card:ℝ)≠0 := by exact_mod_cast hS.ne'
    simp only [and_true,filter_const,ite_true,div_self hS',mul_one] at hh
    unfold forestMarkProb forestMarkCount
    convert hh using 4
    ext a
    simp only [mem_filter]
  have hr (i : ForestPosition s) :
      (((forestLabelings H G (.cons c s) p).filter (fun a=>forestPosLabel s (e a).2 i=x)).card:ℝ)/
        ((forestLabelings H G (.cons c s) p).card:ℝ) = forestMarkProb H G s p i x := by
    have hh := forest_split_first_prob H G c s p (fun _=>True) (fun a=>forestPosLabel s a i=x)
    have hC' : ((forestLabelings H G (ForestTop c) p).card:ℝ)≠0 := by exact_mod_cast hC.ne'
    simp only [true_and,filter_const,ite_true,div_self hC',one_mul] at hh
    unfold forestMarkProb forestMarkCount
    convert hh using 4
    ext a
    simp only [mem_filter]
  exact ⟨fun u=>hl (.inl u),fun i=>hl (.inr (.inl i)),hr⟩

variable [Fintype X]

theorem forest_actual_forest_mark_upper_two (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (t : ForestShape) (b : ℕ) (ht : t.maxWidth≤b) (i : ForestPosition t)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (x : X) (hx : x∈H) :
    forestMarkProb H G t none i x≤2/(H.card:ℝ) := by
  classical
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    have hC := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
    have hS := forest_labelings_pos_of_allowed H G hH s none hp
    have hwidth := (max_le_iff.mp (max_le_iff.mp ht).2)
    obtain ⟨he,he',he''⟩ := forest_split_component_mark H G c s none x hC hS
    rcases i with u|(i|i)
    · rw [he]
      exact forest_actual_mark_upper_two H G D c b hwidth.1 (.inl u) hD hN hd hav hdeg hbranch x hx
    · rw [he']
      exact forest_actual_mark_upper_two H G D c b hwidth.1 (.inr (.inl i)) hD hN hd hav hdeg hbranch x hx
    · rw [he'']
      exact hs hwidth.2 i

omit [Fintype X] in
theorem forest_split_cross_collision_exact (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (p : Option X) (i : ForestPosition (ForestTop c)) (j : ForestPosition s) :
    let e := forest_split_first_equiv (X:=X) c s
    (((forestLabelings H G (.cons c s) p).filter (fun a=>
      forestPosLabel (ForestTop c) (e a).1 i=forestPosLabel s (e a).2 j)).card:ℝ) /
      ((forestLabelings H G (.cons c s) p).card:ℝ) =
      ∑ x∈H,forestMarkProb H G (ForestTop c) p i x*forestMarkProb H G s p j x := by
  classical
  let e := forest_split_first_equiv (X:=X) c s
  let C := forestLabelings H G (.cons c s) p
  let f := fun a=>forestPosLabel (ForestTop c) (e a).1 i
  let g := fun a=>forestPosLabel s (e a).2 j
  let S := C.filter (fun a=>f a=g a)
  have hS : S.filter (fun z=>f z∈H)=S := by
    apply filter_eq_self.mpr
    intro a ha
    have hz : a∈C := (mem_filter.mp ha).1
    have hz' := (forest_split_first_support H G c s p a).mp hz
    exact ((forest_hom_labeling_position_iff H G (ForestTop c) p (e a).1).mp hz'.1).1 i
  have he := sum_card_fiberwise_eq_card_filter S H f
  rw [hS] at he
  dsimp only
  change (S.card:ℝ)/(C.card:ℝ)=_
  rw [←he,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro x hx
  have hF : S.filter (fun a=>f a=x)=C.filter (fun a=>f a=x ∧ g a=x) := by
    ext a
    simp only [S,mem_filter]
    constructor
    · rintro ⟨⟨ha,he⟩,hx⟩
      exact ⟨ha,hx,he.symm.trans hx⟩
    · rintro ⟨ha,hi,hj⟩
      exact ⟨⟨ha,hi.trans hj.symm⟩,hi⟩
  rw [hF]
  have h := forest_split_first_prob H G c s p
    (fun a=>forestPosLabel (ForestTop c) a i=x) (fun b=>forestPosLabel s b j=x)
  unfold forestMarkProb forestMarkCount
  convert h using 5 <;> ext a <;> simp only [mem_filter]

omit [Fintype X] [DecidableEq X] in
def forest_split_pos_equiv (c s : ForestShape) :
    ForestPosition (.cons c s) ≃ ForestPosition (ForestTop c) ⊕ ForestPosition s where
  toFun := fun i=>match i with
    | .inl _ => .inl (.inl ())
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr j) => .inr j
  invFun := fun i=>match i with
    | .inl (.inl _) => .inl ()
    | .inl (.inr (.inl i)) => .inr (.inl i)
    | .inl (.inr (.inr j)) => nomatch j
    | .inr j => .inr (.inr j)
  left_inv := by rintro (u|(i|i)) <;> rfl
  right_inv := by
    rintro ((u|(i|i))|j)
    · rfl
    · rfl
    · exact nomatch i
    · rfl

omit [Fintype X] [DecidableEq X] in
theorem forest_split_pos_labels (c s : ForestShape) (a : ForestLabeling X (.cons c s))
    (i : ForestPosition (.cons c s)) :
    let e := forest_split_first_equiv (X:=X) c s
    forestPosLabel (.cons c s) a i =
      (forest_split_pos_equiv c s i).elim
        (forestPosLabel (ForestTop c) (e a).1)
        (forestPosLabel s (e a).2) := by
  rcases a with ⟨x,u,v⟩
  rcases i with z|(i|i) <;> rfl

omit [Fintype X] in
theorem forest_collision_split_le (H : Finset X) (G : SimpleGraph X) (c s : ForestShape)
    (β : ℝ)
    (hC : 0<(forestLabelings H G (ForestTop c) none).card)
    (hS : 0<(forestLabelings H G s none).card)
    (hβ' : ∀ (j : ForestPosition s) x, x∈H → forestMarkProb H G s none j x≤β) :
    forestHomCollisionMass H G (.cons c s)≤
      forestHomCollisionMass H G (ForestTop c)+forestHomCollisionMass H G s+
      ((ForestTop c).mass:ℝ)*(s.mass:ℝ)*β := by
  classical
  let e := forest_split_first_equiv (X:=X) c s
  let C := forestLabelings H G (.cons c s) none
  let L : ForestLabeling X (.cons c s)→Prop := fun a=>¬Function.Injective (forestPosLabel (ForestTop c) (e a).1)
  let R : ForestLabeling X (.cons c s)→Prop := fun a=>¬Function.Injective (forestPosLabel s (e a).2)
  let U := (univ : Finset (ForestPosition (ForestTop c))).product (univ : Finset (ForestPosition s))
  let Pair := fun (ij : ForestPosition (ForestTop c) × ForestPosition s) =>
    C.filter (fun a=>forestPosLabel (ForestTop c) (e a).1 ij.1=forestPosLabel s (e a).2 ij.2)
  have hsub : C.filter (fun a=>¬Function.Injective (forestPosLabel (.cons c s) a)) ⊆
      C.filter L ∪ C.filter R ∪ U.biUnion Pair := by
    intro a ha
    obtain ⟨ha,hinj⟩ := mem_filter.mp ha
    by_contra h
    apply hinj
    have hL : Function.Injective (forestPosLabel (ForestTop c) (e a).1) := by
      by_contra hh
      exact h (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,hh⟩)))
    have hR : Function.Injective (forestPosLabel s (e a).2) := by
      by_contra hh
      exact h (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ha,hh⟩)))
    have hCross (i : ForestPosition (ForestTop c)) (j : ForestPosition s) :
        forestPosLabel (ForestTop c) (e a).1 i≠forestPosLabel s (e a).2 j := by
      intro hh
      exact h (mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,
        mem_filter.mpr ⟨ha,hh⟩⟩))
    intro i j hij
    rw [forest_split_pos_labels,forest_split_pos_labels] at hij
    apply (forest_split_pos_equiv c s).injective
    rcases hI : forest_split_pos_equiv c s i with a'|a' <;>
      rcases hJ : forest_split_pos_equiv c s j with b'|b' <;>
      simp only [hI,hJ,Sum.elim_inl,Sum.elim_inr] at hij
    · exact congrArg Sum.inl (hL hij)
    · exact False.elim (hCross _ _ hij)
    · exact False.elim (hCross _ _ hij.symm)
    · exact congrArg Sum.inr (hR hij)
  have hcard : (C.filter (fun a=>¬Function.Injective (forestPosLabel (.cons c s) a))).card≤
      (C.filter L).card+(C.filter R).card+∑ ij∈U,(Pair ij).card := by
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    exact add_le_add (card_union_le _ _) card_biUnion_le
  have hl :=
    forest_split_first_prob H G c s none (fun a=>¬Function.Injective (forestPosLabel (ForestTop c) a)) (fun _=>True)
  have hr :=
    forest_split_first_prob H G c s none (fun _=>True) (fun a=>¬Function.Injective (forestPosLabel s a))
  have hC' : ((forestLabelings H G (ForestTop c) none).card:ℝ)≠0 := by exact_mod_cast hC.ne'
  have hS' : ((forestLabelings H G s none).card:ℝ)≠0 := by exact_mod_cast hS.ne'
  have hLeft : ((C.filter L).card:ℝ)/(C.card:ℝ)=forestHomCollisionMass H G (ForestTop c) := by
    simp only [and_true,filter_const,ite_true,div_self hS',mul_one] at hl
    unfold forestHomCollisionMass
    convert hl using 4
    ext a
    simp only [mem_filter]
  have hRight : ((C.filter R).card:ℝ)/(C.card:ℝ)=forestHomCollisionMass H G s := by
    simp only [true_and,filter_const,ite_true,div_self hC',one_mul] at hr
    unfold forestHomCollisionMass
    convert hr using 4
    ext a
    simp only [mem_filter]
  have hPair : ∀ ij∈U,((Pair ij).card:ℝ)/(C.card:ℝ)≤β := by
    rintro ⟨i,j⟩ hij
    dsimp [Pair]
    rw [forest_split_cross_collision_exact H G c s none i j]
    calc
      _ ≤ ∑ x∈H,forestMarkProb H G (ForestTop c) none i x*β :=
        sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_left (hβ' j x hx) (by unfold forestMarkProb; positivity))
      _ = _ := by rw [←sum_mul,forest_mark_sum_one H G _ none i hC,one_mul]
  have hSum : (∑ ij∈U,((Pair ij).card:ℝ)/(C.card:ℝ))≤
      ((ForestTop c).mass:ℝ)*(s.mass:ℝ)*β := by
    apply (sum_le_sum hPair).trans
    have hU : U.card=(ForestTop c).mass*s.mass := by
      dsimp [U]
      rw [Fintype.card_prod,forest_position_card,forest_position_card]
    simp [hU,Nat.cast_mul]
  unfold forestHomCollisionMass
  change ((C.filter (fun a=>¬Function.Injective (forestPosLabel (.cons c s) a))).card:ℝ)/(C.card:ℝ)≤_
  have hMass := div_le_div_of_nonneg_right (show (_:ℝ)≤_ from (Nat.cast_le.mpr hcard)) (show (0:ℝ)≤C.card from Nat.cast_nonneg _)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum,add_div,add_div,sum_div,hLeft,hRight] at hMass
  exact hMass.trans (add_le_add_right hSum _)

/-- The complete homomorphism collision bill for a literal forest, not
just its individual components. The cross-component cost is even
smaller and is covered by the existing host-size square term. -/
theorem forest_actual_forest_collision (H : Finset X) (G : SimpleGraph X) (D a : ℝ)
    (t : ForestShape) (b L : ℕ) (ht : t.maxWidth≤b)
    (hD : 0<D) (ha : 0<a) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,a≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+2 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hsmall : 2*(H.card:ℝ)*(4352*ω)^L≤1) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    let k := (t.mass:ℝ)
    forestHomCollisionMass H G t≤k*(((b+2:ℕ)^L:ℝ)*(5/(3*a))+k*(4/(H.card:ℝ))) := by
  classical
  dsimp only
  intro hOp
  let B : ℝ := ((b+2:ℕ)^L:ℝ)*(5/(3*a))
  let d : ℝ := 4/(H.card:ℝ)
  change forestHomCollisionMass H G t≤(t.mass:ℝ)*(B+(t.mass:ℝ)*d)
  have hd' := fun x hx=>ha.trans_le (hd x hx)
  have hH := forest_allowed_nonempty_from_degree H G hd'
  have hp : (forestAllowed H G none).Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  induction t with
  | nil =>
    have hF : ((forestLabelings H G .nil none).filter
        (fun a=>¬Function.Injective (forestPosLabel .nil a))) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_filter.mp hx).2 (fun {a b} _=>nomatch a)
    unfold forestHomCollisionMass
    rw [hF]
    simp [ForestShape.mass]
  | cons c s ic is =>
    have ht' := (max_le_iff.mp (max_le_iff.mp ht).2)
    have hC := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
    have hS := forest_labelings_pos_of_allowed H G hH s none hp
    have hL := forest_actual_tree_collision H G D a c b L ht'.1 hD ha hN hd hav hdeg hbranch ω hω hω1 hω' hsmall hOp
    have hR := is ht'.2
    let k := ((ForestTop c).mass:ℝ)
    let l := (s.mass:ℝ)
    change forestHomCollisionMass H G (ForestTop c)≤k*(B+k*d) at hL
    change forestHomCollisionMass H G s≤l*(B+l*d) at hR
    have hMass : ((ForestShape.cons c s).mass:ℝ)=k+l := by
      unfold k l ForestTop
      simp [ForestShape.mass]
    rw [hMass]
    have hSplit := forest_collision_split_le H G c s (2/(H.card:ℝ)) hC hS
      (fun i x hx=>forest_actual_forest_mark_upper_two H G D s b ht'.2 i hD hN hd' hav hdeg
        (fun s hs=>hbranch s (by omega)) x hx)
    apply hSplit.trans
    calc
      _ ≤ k*(B+k*d)+l*(B+l*d)+k*l*(2/(H.card:ℝ)) := by
        exact add_le_add_left (add_le_add hL hR) _
      _ = (k+l)*(B+(k+l)*d)-k*l*(6/(H.card:ℝ)) := by
        unfold d
        ring
      _ ≤ _ := sub_le_self _ (by unfold k l; positivity)

end
end JSP960.CriticalQuery.FixedSample

