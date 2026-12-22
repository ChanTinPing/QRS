module

public import CriticalQueryTrueResidualForestChordConnector
public import CriticalQueryTrueResidualForestChordRelabel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestMarkPairProb (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (p : Option X) (i j : ForestPosition t) (x y : X) : ℝ :=
  (((forestLabelings H G t p).filter (fun a=>forestPosLabel t a i=x ∧ forestPosLabel t a j=y)).card:ℝ)/
    ((forestLabelings H G t p).card:ℝ)

/-- Exact two-mark disintegration at a literal root; even the zero
support cases are kept in the finite formula. -/
theorem forest_mark_root_joint_prob (H : Finset X) (G : SimpleGraph X)
    (c s : ForestShape) (p : Option X) (i : ForestPosition c) (x y : X) :
    forestMarkPairProb H G (.cons c s) p (.inl ()) (.inr (.inl i)) x y =
      forestMarkProb H G (.cons c s) p (.inl ()) x * forestMarkProb H G c (some x) i y := by
  classical
  unfold forestMarkPairProb forestMarkProb
  change (((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x ∧
      forestPosLabel (.cons c s) a (.inr (.inl i))=y)).card:ℝ)/_ =
    (((forestLabelings H G (.cons c s) p).filter (fun a=>forestLabelRoot a=x)).card:ℝ)/_ *
      ((forestMarkCount H G c (some x) i y:ℝ) / _)
  rw [forest_mark_root_child_joint_count,forest_labelings_root_fiber_card]
  by_cases hx : x∈forestAllowed H G p
  · rw [ite_eq_left hx,ite_eq_left hx,Nat.cast_mul,Nat.cast_mul]
    let D := ((forestLabelings H G c (some x)).card:ℝ)
    let q := (forestMarkCount H G c (some x) i y:ℝ)
    let R := ((forestLabelings H G s p).card:ℝ)
    let tot := ((forestLabelings H G (.cons c s) p).card:ℝ)
    change q*R/tot=D*R/tot*(q/D)
    by_cases hd : D=0
    · have hh : (forestLabelings H G c (some x)).card=0 := by dsimp [D] at hd; exact_mod_cast hd
      have hq : forestMarkCount H G c (some x) i y=0 :=
        Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans hh.le)
      have hq' : q=0 := by simp [q,hq]
      simp [hq',hd]
    · by_cases htot : tot=0
      · simp [htot]
      · field_simp [hd,htot]
  · simp [hx]

variable [Fintype X]

/-- Rerooting one of any two labels is an exact joint law identity, not
merely an equality of its two individual marginals. -/
theorem forest_any_mark_pair_reroot (H : Finset X) (G : SimpleGraph X) (c : ForestShape)
    (i j : ForestPosition (ForestTop c)) (hij : i≠j) (b : ℕ) (hb : c.maxWidth≤b) :
    ∃ d, ∃ m : ForestPosition d, d.maxWidth≤b+1 ∧
      ∀ x y,
        forestMarkPairProb H G (ForestTop c) none i j x y =
          forestMarkProb H G (ForestTop c) none i x * forestMarkProb H G d (some x) m y := by
  classical
  obtain ⟨d,E,hE,hi⟩ := forest_mark_reroot c i
  have htot := forest_hom_reroot_total_count H G _ _ E hE i
  have hm : E j≠Sum.inl () := by
    rw [←hi]
    exact fun h=>hij (E.injective h.symm)
  rcases h : E j with u|(z|z)
  · cases u
    exact False.elim (hm h)
  · refine ⟨d,z,forest_top_reroot_width c d b E hE hb,?_⟩
    intro x y
    have he := forest_hom_relabel_event H G _ _ E hE (fun f=>f i=x ∧ f j=y)
    dsimp only at he
    simp only [hi,h] at he
    have he' := forest_hom_reroot_count H G _ _ E hE i x
    rw [hi] at he'
    have hL : forestMarkPairProb H G (ForestTop c) none i j x y =
        forestMarkPairProb H G (ForestTop d) none (.inl ()) (.inr (.inl z)) x y := by
      unfold forestMarkPairProb
      rw [htot]
      apply congrArg (fun z : ℝ=>z / ((forestLabelings H G (ForestTop d) none).card:ℝ))
      have heR := congrArg (fun n : ℕ=>(n:ℝ)) he
      convert heR using 3
      ext a
      simp only [mem_filter]
    have hM : forestMarkProb H G (ForestTop d) none (.inl ()) x =
        forestMarkProb H G (ForestTop c) none i x := by
      unfold forestMarkProb forestMarkCount
      rw [←he',htot]
    rw [hL,forest_mark_root_joint_prob,hM]
  · exact nomatch z

omit [Fintype X] in
theorem forest_mark_conditional_atom (H : Finset X) (G : SimpleGraph X) (D a : ℝ)
    (t : ForestShape) (b : ℕ) (ht : t.maxWidth≤b)
    (i : ForestPosition t) (x y : X) (hx : x∈H) (hy : y∈H)
    (ha : 0<a) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,a≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hbranch : ∀ s,s.maxWidth≤b → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32) :
    forestMarkProb H G t (some x) i y≤5/(3*a) := by
  classical
  have hd' := fun x hx=>ha.trans_le (hd x hx)
  have hH := forest_allowed_nonempty_from_degree H G hd'
  induction t generalizing x with
  | nil => exact nomatch i
  | cons c s hc hs =>
    have hT := forest_labelings_pos_of_allowed H G hH (.cons c s) (some x) (hH x hx)
    have hC : c.maxWidth≤b := ((max_le_iff.mp (max_le_iff.mp ht).2).1)
    have hS : s.maxWidth≤b := ((max_le_iff.mp (max_le_iff.mp ht).2).2)
    rcases i with u|(i|i)
    · cases u
      rw [forest_mark_actual_tilted_step H G D c s x y hx hy hD hN hd' hav hT]
      apply forest_actual_marked_atom H G _ a ha hd
      · intro z hz
        have hr := abs_le.mp (hbranch c hC z hz)
        constructor <;> linarith [hr.1,hr.2]
      · exact hx
      · exact hy
    · rw [forest_mark_prob_child H G c s (some x) i y hT]
      let R := forestAllowed H G (some x)
      let W : X→ℝ := fun y=>((forestLabelings H G c (some y)).card:ℝ)
      change (∑ y'∈R,W y'/(∑ z∈R,W z)*forestMarkProb H G c (some y') i y)≤_
      have hW : ∀ y',0≤W y' := fun y'=>Nat.cast_nonneg _
      have hsum : 0<∑ z∈R,W z := by
        obtain ⟨z,hz⟩ := hH x hx
        have hz' : z∈H := (mem_filter.mp hz).1
        have hh := forest_labelings_pos_of_allowed H G hH c (some z) (hH z hz')
        have hpos : 0<W z := by dsimp [W]; exact_mod_cast hh
        exact hpos.trans_le (single_le_sum (fun z _=>hW z) hz)
      calc
        _ ≤ ∑ y'∈R,W y'/(∑ z∈R,W z)*(5/(3*a)) :=
          sum_le_sum (fun z hz=>mul_le_mul_of_nonneg_left
            (hc hC i z (mem_filter.mp hz).1) (div_nonneg (hW z) hsum.le))
        _ = _ := by rw [←sum_mul,←sum_div,div_self hsum.ne',one_mul]
    · rw [forest_mark_prob_sibling H G c s (some x) i y hT]
      exact hs hS i x hx

/-- Pointwise pair bound under the actual hom law, uniformly for two
distinct typed positions. This is the near-pair collision cost. -/
theorem forest_actual_pair_atom (H : Finset X) (G : SimpleGraph X) (D a : ℝ)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b)
    (i j : ForestPosition (ForestTop c)) (hij : i≠j) (x y : X) (hx : x∈H) (hy : y∈H)
    (ha : 0<a) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,a≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32) :
    forestMarkPairProb H G (ForestTop c) none i j x y≤
      forestMarkProb H G (ForestTop c) none i x*(5/(3*a)) := by
  obtain ⟨d,m,hb,h⟩ := forest_any_mark_pair_reroot H G c i j hij b hc
  rw [h x y]
  exact mul_le_mul_of_nonneg_left
    (forest_mark_conditional_atom H G D a d (b+1) hb m x y hx hy ha hD hN hd hav hbranch)
    (by unfold forestMarkProb; positivity)

omit [Fintype X] in
theorem forest_pair_collision_prob_exact (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (p : Option X) (i j : ForestPosition t) :
    (((forestLabelings H G t p).filter (fun a=>forestPosLabel t a i=forestPosLabel t a j)).card:ℝ)/
      ((forestLabelings H G t p).card:ℝ) =
      ∑ x∈H,forestMarkPairProb H G t p i j x x := by
  classical
  let S := (forestLabelings H G t p).filter (fun a=>forestPosLabel t a i=forestPosLabel t a j)
  have he := sum_card_fiberwise_eq_card_filter S H (fun a=>forestPosLabel t a i)
  have hS : S.filter (fun a=>forestPosLabel t a i∈H)=S := by
    apply filter_eq_self.mpr
    intro a ha
    exact (forest_hom_labeling_position_iff H G t p a).mp (mem_filter.mp ha).1 |>.1 i
  have hF : ∀ x, S.filter (fun a=>forestPosLabel t a i=x) =
      (forestLabelings H G t p).filter (fun a=>forestPosLabel t a i=x ∧ forestPosLabel t a j=x) := by
    intro x
    ext a
    simp only [S,mem_filter]
    constructor
    · rintro ⟨⟨h,ha⟩,hx⟩
      exact ⟨h,hx,ha.symm.trans hx⟩
    · rintro ⟨h,hi,hj⟩
      exact ⟨⟨h,hi.trans hj.symm⟩,hi⟩
  rw [hS] at he
  unfold forestMarkPairProb
  rw [←sum_div]
  apply congrArg (fun x : ℝ=>x/((forestLabelings H G t p).card:ℝ))
  change (S.card:ℝ)=_
  rw [←Nat.cast_sum,←he]
  exact_mod_cast (sum_congr rfl (fun x hx=>congrArg Finset.card (hF x)))

theorem forest_actual_pair_collision_bound (H : Finset X) (G : SimpleGraph X) (D a : ℝ)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b)
    (i j : ForestPosition (ForestTop c)) (hij : i≠j)
    (ha : 0<a) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,a≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32) :
    (((forestLabelings H G (ForestTop c) none).filter
      (fun a=>forestPosLabel (ForestTop c) a i=forestPosLabel (ForestTop c) a j)).card:ℝ)/
      ((forestLabelings H G (ForestTop c) none).card:ℝ)≤5/(3*a) := by
  classical
  have hH := forest_allowed_nonempty_from_degree H G (fun x hx=>ha.trans_le (hd x hx))
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  rw [forest_pair_collision_prob_exact]
  calc
    _ ≤ ∑ x∈H,forestMarkProb H G (ForestTop c) none i x*(5/(3*a)) := sum_le_sum (fun x hx=>
      forest_actual_pair_atom H G D a c b hc i j hij x x hx hx ha hD hN hd hav hbranch)
    _ = _ := by rw [←sum_mul,forest_mark_sum_one H G _ none i hS,one_mul]

end
end JSP960.CriticalQuery.FixedSample

