module

public import CriticalQueryTrueResidualForestChordPhysicalPair
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestPhysicalMarkKernel (H : Finset X) (G : SimpleGraph X) (D : ℝ) (c : ForestShape) : X→X→ℝ :=
  let A := forestAdjMatrix G
  let P := forestHostTransition H A
  let C := forestBranchPsi H (forestHostStationary H A) P (forestHostField H A D) c
  forestTiltedKernel H P C

def forestPhysicalMarkEval (H : Finset X) (G : SimpleGraph X) (D : ℝ) (y : X) :
    List ForestShape→X→ℝ
  | [] => forestPoint y
  | c::s => forestKernelApply H (forestPhysicalMarkKernel H G D c) (forestPhysicalMarkEval H G D y s)

theorem forest_raw_mark_row_physical (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (x y : X) (hx : x∈H) (hy : y∈H)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    forestRawMarkRow H G c (some x) y=forestPhysicalMarkKernel H G D c x y := by
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp := hH x hx
  have hS := forest_labelings_pos_of_allowed H G hH (.cons c .nil) (some x) hp
  have h := forest_mark_actual_path H G hH (.cons c .nil) (some x) (.inl ()) y hp
  rw [show forestMarkSteps (.cons c .nil) (.inl ())=[c] from rfl,forestRawMarkEval] at h
  exact h.symm.trans (forest_mark_actual_tilted_step H G D c .nil x y hx hy hD hN hd hav hS)

theorem forest_raw_mark_eval_physical (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (s : List ForestShape) (hs : s≠[]) (x y : X) (hx : x∈H) (hy : y∈H)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    forestRawMarkEval H G (some x) y s=forestPhysicalMarkEval H G D y s x := by
  classical
  induction s generalizing x with
  | nil => exact False.elim (hs rfl)
  | cons c s ih =>
    cases s with
    | nil =>
      rw [forestRawMarkEval,forestPhysicalMarkEval,forestPhysicalMarkEval,
        forest_raw_mark_row_physical H G D c x y hx hy hD hN hd hav]
      unfold forestKernelApply forestPoint
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',ite_eq_left hy]
    | cons d s =>
      rw [forestRawMarkEval,forestPhysicalMarkEval]
      unfold forestKernelApply
      let W := fun z=>forestRawMarkRow H G c (some x) z *
        forestRawMarkEval H G (some z) y (d::s)
      change ∑ z∈forestAllowed H G (some x),W z =
        ∑ z∈H,forestPhysicalMarkKernel H G D c x z * forestPhysicalMarkEval H G D y (d::s) z
      have hsub : forestAllowed H G (some x) ⊆ H := fun z hz=>(mem_filter.mp hz).1
      have hsum : (∑ z∈forestAllowed H G (some x),W z) = ∑ z∈H,W z :=
        sum_subset hsub (fun z hz hz'=>by dsimp [W]; rw [forest_raw_mark_row_zero H G _ c z hz',zero_mul])
      rw [hsum]
      apply sum_congr rfl
      intro z hz
      dsimp [W]
      rw [forest_raw_mark_row_physical H G D c x z hx hz hD hN hd hav,ih (List.cons_ne_nil d s) z hz]

omit [DecidableEq X] in
/-- Pointwise kernel-family agreement on the actually used indices is
enough to identify the finite composed path. -/
theorem forest_path_eval_prefix_congr (H : Finset X) (K L : ℕ→X→X→ℝ)
    (f : X→ℝ) (n : ℕ) (h : ∀ j<n,K j=L j) :
    forestPathEval H K f n=forestPathEval H L f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forestPathEval,forestPathEval,h n (Nat.lt_succ_self _),ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self _)))]

theorem forest_physical_mark_eval_index (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (y : X) (s : List ForestShape) :
    forestPhysicalMarkEval H G D y s = forestPathEval H
      (fun j=>forestPhysicalMarkKernel H G D ((s.reverse[j]?).getD .nil)) (forestPoint y) s.length := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [forestPhysicalMarkEval,ih]
    simp only [List.length_cons,forestPathEval,List.reverse_cons]
    have hh : (s.reverse++[c])[s.length]?=some c := by
      rw [List.getElem?_append_right (by simp),List.length_reverse,Nat.sub_self]
      rfl
    rw [hh,Option.getD_some]
    apply congrArg (forestKernelApply H (forestPhysicalMarkKernel H G D c))
    apply forest_path_eval_prefix_congr
    intro j hj
    rw [List.getElem?_append_left (by simpa using hj)]

/-- The actual two-mark joint density between the first root and a
descendant is the actual root marginal times the exact nonhomogeneous
path kernel, with its same-tree marginals. -/
theorem forest_actual_root_pair_path (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (i : ForestPosition c) (x y : X) (hx : x∈H) (hy : y∈H)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D) :
    let j : ForestPosition (ForestTop c) := .inr (.inl i)
    let k := (forestMarkSteps c i).length
    let K := fun r=>forestPhysicalAncestorKernel H G D (ForestTop c) j (k-(r+1))
    forestMarkPairProb H G (ForestTop c) none (.inl ()) j x y =
      forestMarkProb H G (ForestTop c) none (.inl ()) x * forestPathEval H K (forestPoint y) k x := by
  dsimp only
  rw [forest_mark_root_joint_prob]
  congr 1
  have hH := forest_allowed_nonempty_from_degree H G hd
  have h := forest_mark_actual_path H G hH c (some x) i y (hH x hx)
  have hn : forestMarkSteps c i≠[] := by
    intro hN
    have hz := forest_mark_steps_length c i
    rw [hN,List.length_nil] at hz
    omega
  rw [h,forest_raw_mark_eval_physical H G D _ hn x y hx hy hD hN hd hav]
  have hE := congrFun (forest_physical_mark_eval_index H G D y (forestMarkSteps c i)) x
  rw [hE]
  apply congrFun
  apply forest_path_eval_prefix_congr
  intro r hr
  unfold forestPhysicalAncestorKernel forestPhysicalAncestorTilt forestPhysicalMarkKernel forestAncestorBranch
  rw [List.getElem?_reverse hr]
  have he : (forestMarkSteps (ForestTop c) (.inr (.inl i)))[(forestMarkSteps c i).length-(r+1)+1]? =
      (forestMarkSteps c i)[(forestMarkSteps c i).length-1-r]? := by
    change (c::forestMarkSteps c i)[(forestMarkSteps c i).length-(r+1)+1]? = _
    rw [List.getElem?_cons_succ]
    congr 1
    omega
  rw [he]

omit [DecidableEq X] in
theorem forest_mark_ancestor_last (t : ForestShape) (i : ForestPosition t) :
    forestMarkAncestor t i (forestPosDepth t i)=i := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · cases u
      rfl
    · change Sum.inr (Sum.inl (forestMarkAncestor c i (forestPosDepth c i)))=_
      rw [hc]
    · change Sum.inr (Sum.inr (forestMarkAncestor s i (forestPosDepth s i)))=_
      rw [hs]

omit [DecidableEq X] in
theorem forest_mark_ancestor_first_is_root (t : ForestShape) (i : ForestPosition t) :
    forestPosRoot t (forestMarkAncestor t i 0) := by
  induction t with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · trivial
    · trivial
    · exact hs i

omit [DecidableEq X] in
theorem forest_mark_ancestors_adj (t : ForestShape) (i : ForestPosition t) (k : ℕ)
    (hk : k<forestPosDepth t i) :
    forestPosAdj t (forestMarkAncestor t i k) (forestMarkAncestor t i (k+1)) := by
  induction t generalizing k with
  | nil => exact nomatch i
  | cons c s hc hs =>
    rcases i with u|(i|i)
    · exact False.elim (Nat.not_lt_zero _ hk)
    · cases k with
      | zero => exact forest_mark_ancestor_first_is_root c i
      | succ k =>
        change k+1<forestPosDepth c i+1 at hk
        exact hc i k (by omega)
    · exact hs i k hk

omit [DecidableEq X] in
theorem forest_top_mark_ancestor_first (c : ForestShape) (i : ForestPosition (ForestTop c)) :
    forestMarkAncestor (ForestTop c) i 0=.inl () := by
  rcases i with u|(i|i)
  · rfl
  · rfl
  · exact nomatch i

variable [Fintype X]

/-- Relative joint law of an actual root/descendant pair, in a single
physical host homomorphism tree. The receiving marginal is exactly the
descendant's own unconditional marginal in that same tree. -/
theorem forest_actual_root_pair_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (i : ForestPosition c) (hc : c.maxWidth≤b)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let j : ForestPosition (ForestTop c) := .inr (.inl i)
    let d := forestPosDepth (ForestTop c) j
    let μ := forestMarkProb H G (ForestTop c) none (.inl ()) x
    let ν := forestMarkProb H G (ForestTop c) none j y
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    |forestMarkPairProb H G (ForestTop c) none (.inl ()) j x y-μ*ν|≤
      (2*(H.card:ℝ)*(4352*ω)^d)*(μ*ν) := by
  dsimp only
  intro hOp
  let j : ForestPosition (ForestTop c) := .inr (.inl i)
  let k := (forestMarkSteps c i).length
  let K := fun r=>forestPhysicalAncestorKernel H G D (ForestTop c) j (k-(r+1))
  let μ := forestMarkProb H G (ForestTop c) none (.inl ()) x
  let ν := forestMarkProb H G (ForestTop c) none j y
  have hk : k=forestPosDepth (ForestTop c) j := forest_mark_steps_length c i
  have hb : 0+k<(forestMarkSteps (ForestTop c) j).length := by rw [forest_mark_steps_length,←hk,zero_add]; omega
  have hPath := forest_actual_root_pair_path H G D c i x y hx hy hD hN hd hav
  change forestMarkPairProb H G (ForestTop c) none (.inl ()) j x y=
    μ*forestPathEval H K (forestPoint y) k x at hPath
  have h := forest_actual_ancestor_endpoint_relative H G D c b j 0 k hb hc hD hN hd hav hdeg hbranch ω hω hω1 x y hx hy hOp
  change |forestPathEval H (fun r=>forestPhysicalAncestorKernel H G D (ForestTop c) j (0+(k-(r+1))))
      (forestPoint y) k x /
    forestAncestorMarginal H G (ForestTop c) none j (0+(k-0)) y-1|≤_ at h
  simp only [zero_add,Nat.sub_zero] at h
  have hn : forestAncestorMarginal H G (ForestTop c) none j k y=ν := by
    unfold forestAncestorMarginal ν
    rw [hk,forest_mark_ancestor_last]
  rw [hn] at h
  let v := forestPathEval H K (forestPoint y) k x
  have hμ : 0≤μ := by unfold μ forestMarkProb; positivity
  have hHost := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hHost (ForestTop c) none hp
  have hZ : 0<∑ x∈H,forestHostDegree H (forestAdjMatrix G) x := by rw [hav]; positivity
  have hν : 0<ν := by
    have hv := (forest_mark_actual_marginal_ratio H G D c b j hc hD hN hd hav hS hdeg hbranch y hy).1
    exact (mul_pos (by norm_num : (0:ℝ)<3/4) (div_pos (hd y hy) hZ)).trans_le hv
  have he : μ*v-μ*ν=(v/ν-1)*(μ*ν) := by field_simp [hν.ne']
  change |forestMarkPairProb H G (ForestTop c) none (.inl ()) j x y-μ*ν|≤_
  rw [hPath,←hk]
  change |μ*v-μ*ν|≤_
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg hμ hν.le)]
  exact mul_le_mul_of_nonneg_right h (mul_nonneg hμ hν.le)

end
end JSP960.CriticalQuery.FixedSample
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*}

def forestStepBall (A : X→Finset X) (x : X) : ℕ→Finset X
  | 0 => {x}
  | k+1 => (forestStepBall A x k).biUnion (fun y=>insert y (A y))

theorem forest_step_ball_card (A : X→Finset X) (x : X) (b : ℕ)
    (hb : ∀ y,(A y).card≤b) (k : ℕ) :
    (forestStepBall A x k).card≤(b+1)^k := by
  induction k with
  | zero => simp [forestStepBall]
  | succ k ih =>
    rw [forestStepBall,pow_succ]
    refine card_biUnion_le.trans ((sum_le_sum fun y hy=> (card_insert_le y (A y)).trans (Nat.add_le_add_right (hb y) 1)).trans ?_)
    rw [sum_const_nat (fun _ _=>rfl)]
    exact Nat.mul_le_mul_right _ ih

theorem forest_step_ball_mono (A : X→Finset X) (x : X) (k l : ℕ) (h : k≤l) :
    forestStepBall A x k ⊆ forestStepBall A x l := by
  induction h with
  | refl => exact Subset.rfl
  | step h ih =>
    intro y hy
    rw [forestStepBall,mem_biUnion]
    exact ⟨y,ih hy,mem_insert_self _ _⟩

theorem forest_step_ball_of_chain (A : X→Finset X) (f : ℕ→X) (n : ℕ)
    (h : ∀ j<n,f (j+1)∈A (f j)) :
    f n∈forestStepBall A (f 0) n := by
  induction n with
  | zero => simp [forestStepBall]
  | succ n ih =>
    rw [forestStepBall,mem_biUnion]
    exact ⟨f n,ih (fun j hj=>h j (Nat.lt_trans hj (Nat.lt_succ_self n))),
      mem_insert_of_mem (h n (Nat.lt_succ_self n))⟩

def forestTemplateNeighbors (t : ForestShape) (x : ForestPosition t) : Finset (ForestPosition t) :=
  univ.filter (fun y=>forestPosAdj t x y)

theorem forest_template_neighbors_card (t : ForestShape) (x : ForestPosition t) :
    (forestTemplateNeighbors t x).card =
      forestPosChildWidth t x+(if forestPosRoot t x then 0 else 1) := by
  calc
    _ = ∑ y : ForestPosition t,if forestPosAdj t x y then (1:ℕ) else 0 := by
      rw [←sum_filter]
      simp [forestTemplateNeighbors]
    _ = _ := forest_pos_adj_degree t x

theorem forest_top_ball_card (c : ForestShape) (i : ForestPosition (ForestTop c)) (B k : ℕ)
    (hB : c.maxWidth≤B) :
    (forestStepBall (forestTemplateNeighbors (ForestTop c)) i k).card≤(B+2)^k := by
  apply forest_step_ball_card (forestTemplateNeighbors (ForestTop c)) i (B+1) _ k
  intro y
  rw [forest_template_neighbors_card]
  have hb := (forest_max_width_iff_child_width c B).mp hB
  rcases y with u|(x|x)
  · rw [ite_eq_left (show forestPosRoot (ForestTop c) (.inl u) from trivial),add_zero]
    exact hb.1.trans (Nat.le_succ _)
  · rw [ite_eq_right (show ¬forestPosRoot (ForestTop c) (.inr (.inl x)) from id)]
    exact Nat.add_le_add_right (hb.2 x) 1
  · exact nomatch x

/-- A coordinate which a reroot chart places at depth at most L lies in
the original graph ball of the old marked root. Thus the long/short
split does not depend on any arbitrary preorder labels. -/
theorem forest_reroot_mark_in_old_ball (c d : ForestShape)
    (E : ForestPosition (ForestTop c) ≃ ForestPosition (ForestTop d))
    (hE : ∀ x y,forestPosAdj (ForestTop c) x y ↔ forestPosAdj (ForestTop d) (E x) (E y))
    (i j : ForestPosition (ForestTop c)) (hi : E i=.inl ()) (L : ℕ)
    (hL : forestPosDepth (ForestTop d) (E j)≤L) :
    j∈forestStepBall (forestTemplateNeighbors (ForestTop c)) i L := by
  let f := fun k=>E.symm (forestMarkAncestor (ForestTop d) (E j) k)
  let k := forestPosDepth (ForestTop d) (E j)
  have h := forest_step_ball_of_chain (forestTemplateNeighbors (ForestTop c)) f k
    (fun l hl=> by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      apply (hE _ _).mpr
      dsimp [f]
      simp only [Equiv.apply_symm_apply]
      exact forest_mark_ancestors_adj _ _ l hl)
  have h0 : f 0=i := by
    dsimp [f]
    rw [forest_top_mark_ancestor_first,←hi,Equiv.symm_apply_apply]
  have h1 : f k=j := by
    dsimp [f,k]
    rw [forest_mark_ancestor_last,Equiv.symm_apply_apply]
  rw [h0,h1] at h
  exact forest_step_ball_mono _ _ _ _ hL h

end
end JSP960.CriticalQuery.FixedSample
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Physical relative factorization for two arbitrary labels outside the
finite near ball of the first. It preserves their original two marginals. -/
theorem forest_actual_pair_far_relative (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (i j : ForestPosition (ForestTop c))
    (hfar : j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i L)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+2 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1) (x y : X) (hx : x∈H) (hy : y∈H) :
    let A := forestAdjMatrix G
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let μ := forestMarkProb H G (ForestTop c) none i x
    let ν := forestMarkProb H G (ForestTop c) none j y
    (∀ g : X→ℝ,forestL2 H w (forestKernelApply H (fun x y=>P x y-w y) g)≤ω*forestL2 H w g) →
    |forestMarkPairProb H G (ForestTop c) none i j x y-μ*ν|≤
      (2*(H.card:ℝ)*(4352*ω)^L)*(μ*ν) := by
  classical
  dsimp only
  intro hOp
  obtain ⟨d,E,hE,hi⟩ := forest_mark_reroot c i
  have hDepth : L<forestPosDepth (ForestTop d) (E j) := by
    apply Nat.lt_of_not_ge
    exact fun h=>hfar (forest_reroot_mark_in_old_ball c d E hE i j hi L h)
  have htot := forest_hom_reroot_total_count H G _ _ E hE i
  have hMar (v : ForestPosition (ForestTop c)) (z : X) :
      forestMarkProb H G (ForestTop c) none v z =
        forestMarkProb H G (ForestTop d) none (E v) z := by
    unfold forestMarkProb forestMarkCount
    rw [forest_hom_reroot_count H G _ _ E hE v z,htot]
  have hPair : forestMarkPairProb H G (ForestTop c) none i j x y =
      forestMarkPairProb H G (ForestTop d) none (E i) (E j) x y := by
    unfold forestMarkPairProb
    rw [htot]
    apply congrArg (fun z : ℝ=>z/((forestLabelings H G (ForestTop d) none).card:ℝ))
    have he := forest_hom_relabel_event H G _ _ E hE (fun f=>f i=x ∧ f j=y)
    have heR := congrArg (fun n : ℕ=>(n:ℝ)) he
    convert heR using 3 <;> ext a <;> simp only [mem_filter]
  rw [hPair,hMar i x,hMar j y,hi]
  have hb := forest_top_reroot_width c d b E hE hc
  rcases h : E j with u|(z|z)
  · rw [h] at hDepth
    exact False.elim (Nat.not_lt_zero _ hDepth)
  · have hr := forest_actual_root_pair_relative H G D d (b+1) z hb hD hN hd hav hdeg
      hbranch ω hω hω1 x y hx hy hOp
    rw [h] at hDepth
    have hmul : 0 ≤
        forestMarkProb H G (ForestTop d) none (.inl ()) x *
        forestMarkProb H G (ForestTop d) none (.inr (.inl z)) y := by
      unfold forestMarkProb
      positivity
    refine hr.trans (mul_le_mul_of_nonneg_right ?_ hmul)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by positivity) hω' hDepth.le) (by positivity)
  · exact nomatch z

theorem forest_actual_mark_upper_two (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b : ℕ) (hc : c.maxWidth≤b) (i : ForestPosition (ForestTop c))
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H, |forestHostDegree H (forestAdjMatrix G) x / D-1|≤1/32)
    (hbranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (x : X) (hx : x∈H) :
    forestMarkProb H G (ForestTop c) none i x≤2/(H.card:ℝ) := by
  classical
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  have hr := (forest_mark_actual_marginal_ratio H G D c b i hc hD hN hd hav hS hdeg hbranch x hx).2
  refine hr.trans ?_
  unfold forestHostStationary
  rw [hav]
  have he : (5/4:ℝ)*(forestHostDegree H (forestAdjMatrix G) x/((H.card:ℝ)*D)) =
      ((5/4:ℝ)*(forestHostDegree H (forestAdjMatrix G) x/D))/(H.card:ℝ) := by
    field_simp [hD.ne',hN.ne']
  rw [he]
  apply div_le_div_of_nonneg_right _ hN.le
  linarith only [(abs_le.mp (hdeg x hx)).2]

theorem forest_actual_far_collision_bound (H : Finset X) (G : SimpleGraph X) (D : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
    (i j : ForestPosition (ForestTop c))
    (hfar : j∉forestStepBall (forestTemplateNeighbors (ForestTop c)) i L)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hd : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x)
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
    (((forestLabelings H G (ForestTop c) none).filter
      (fun a=>forestPosLabel (ForestTop c) a i=forestPosLabel (ForestTop c) a j)).card:ℝ)/
      ((forestLabelings H G (ForestTop c) none).card:ℝ)≤4/(H.card:ℝ) := by
  dsimp only
  intro hOp
  have hH := forest_allowed_nonempty_from_degree H G hd
  have hp : (forestAllowed H G none).Nonempty := by
    classical
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hN : 0<H.card)
    exact ⟨x,mem_filter.mpr ⟨hx,trivial⟩⟩
  have hS := forest_labelings_pos_of_allowed H G hH (ForestTop c) none hp
  rw [forest_pair_collision_prob_exact]
  let μ := forestMarkProb H G (ForestTop c) none i
  let ν := forestMarkProb H G (ForestTop c) none j
  have hPos : ∀ x,0≤μ x ∧ 0≤ν x := fun x=>⟨by unfold μ forestMarkProb; positivity,by unfold ν forestMarkProb; positivity⟩
  calc
    _ ≤ ∑ x∈H,μ x*(4/(H.card:ℝ)) := by
      apply sum_le_sum
      intro x hx
      have hr := forest_actual_pair_far_relative H G D c b L hc i j hfar hD hN hd hav hdeg hbranch
        ω hω hω1 hω' x x hx hx hOp
      have hi : μ x*ν x≥0 := mul_nonneg (hPos x).1 (hPos x).2
      have hj := (mul_le_mul_of_nonneg_right hsmall hi)
      have hk := (abs_le.mp hr).2
      change forestMarkPairProb H G (ForestTop c) none i j x x - μ x*ν x ≤
        (2*(H.card:ℝ)*(4352*ω)^L)*(μ x*ν x) at hk
      have hUpper := forest_actual_mark_upper_two H G D c b hc j hD hN hd hav hdeg
        (fun s hs=>hbranch s (by omega)) x hx
      change ν x≤2/(H.card:ℝ) at hUpper
      have hs := mul_le_mul_of_nonneg_left hUpper (hPos x).1
      rw [show μ x*(4/(H.card:ℝ))=2*(μ x*(2/(H.card:ℝ))) from by ring]
      linarith only [hj,hk,hs]
    _ = _ := by rw [←sum_mul]; rw [forest_mark_sum_one H G _ none i hS,one_mul]

end
end JSP960.CriticalQuery.FixedSample
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- Charge nearby pairs by the conditional-row atom, far pairs by their
smaller product marginal cost; no O(k²/D) collision loss remains. -/
theorem forest_hom_collision_nearfar_union (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (Near : ForestPosition t→Finset (ForestPosition t))
    (W : ℕ) (hW : ∀ i,(Near i).card≤W)
    (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hPN : ∀ i j : ForestPosition t, i≠j → j∈Near i →
      (((forestLabelings H G t none).filter (fun z=>forestPosLabel t z i=forestPosLabel t z j)).card:ℝ)/
      ((forestLabelings H G t none).card:ℝ)≤a)
    (hPF : ∀ i j : ForestPosition t, i≠j → j∉Near i →
      (((forestLabelings H G t none).filter (fun z=>forestPosLabel t z i=forestPosLabel t z j)).card:ℝ)/
      ((forestLabelings H G t none).card:ℝ)≤b) :
    forestHomCollisionMass H G t≤(t.mass:ℝ)*((W:ℝ)*a+(t.mass:ℝ)*b) := by
  classical
  let U := (univ : Finset (ForestPosition t)).product (univ : Finset (ForestPosition t))
  let C := forestLabelings H G t none
  let S : (ForestPosition t × ForestPosition t)→Finset (ForestLabeling X t) :=
    fun (i,j)=>if i=j then ∅ else C.filter (fun z=>forestPosLabel t z i=forestPosLabel t z j)
  have hS : C.filter (fun z=>¬Function.Injective (forestPosLabel t z))=U.biUnion S := by
    ext z
    rw [mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hz,h⟩
      simp only [Function.Injective] at h
      push Not at h
      obtain ⟨i,j,he,hne⟩ := h
      exact ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,by simp [S,hne,hz,he]⟩
    · rintro ⟨⟨i,j⟩,_,hz⟩
      by_cases h : i=j
      · simp [S,h] at hz
      · obtain ⟨hz,he⟩ : z∈C ∧ forestPosLabel t z i=forestPosLabel t z j := by
          simpa [S,h] using hz
        exact ⟨hz,fun f=>h (f he)⟩
  have hC : (0:ℝ)≤C.card := Nat.cast_nonneg _
  have hA : forestHomCollisionMass H G t ≤ ∑ ij∈U,(S ij).card/(C.card:ℝ) := by
    unfold forestHomCollisionMass
    change (((C.filter (fun z=>¬Function.Injective (forestPosLabel t z))).card:ℝ)/(C.card:ℝ))≤_
    rw [hS,←sum_div,←Nat.cast_sum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) hC
  refine hA.trans ?_
  have hU : (∑ ij∈U,(S ij).card/(C.card:ℝ)) =
      ∑ i : ForestPosition t,∑ j : ForestPosition t,(S (i,j)).card/(C.card:ℝ) :=
    Finset.sum_product _ _ (fun ij=>(S ij).card/(C.card:ℝ))
  rw [hU]
  have hOne : ∀ i : ForestPosition t, (∑ j : ForestPosition t,(S (i,j)).card/(C.card:ℝ))≤
      (W:ℝ)*a+(t.mass:ℝ)*b := by
    intro i
    calc
      _ ≤ ∑ j : ForestPosition t, ((if j∈Near i then a else 0)+b) := by
        apply sum_le_sum
        intro j hj
        by_cases he : i=j
        · have hJ : S (i,j)=∅ := by simp [S,he]
          rw [hJ,card_empty,Nat.cast_zero,zero_div]
          exact add_nonneg (by split <;> positivity) hb
        · by_cases hm : j∈Near i
          · rw [ite_eq_left hm]; simp only [S,ite_eq_right he]
            exact (hPN i j he hm).trans (le_add_of_nonneg_right hb)
          · rw [ite_eq_right hm,zero_add]; simp only [S,ite_eq_right he]
            exact hPF i j he hm
      _ = ((Near i).card:ℝ)*a+(t.mass:ℝ)*b := by
        rw [sum_add_distrib,←sum_filter]
        have hf : (univ : Finset (ForestPosition t)).filter (·∈Near i)=Near i := by
          ext j
          simp
        rw [hf]
        simp [forest_position_card]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hW i) ha) _
  calc
    _ ≤ ∑ i : ForestPosition t, ((W:ℝ)*a+(t.mass:ℝ)*b) := sum_le_sum (fun i hi=>hOne i)
    _ = _ := by simp [forest_position_card,mul_add]

variable [Fintype X]

/-- Uniform host homomorphisms of a tree: distinct-label failure has
near-linear cost in component order, plus only host-size pair cost. -/
theorem forest_actual_tree_collision (H : Finset X) (G : SimpleGraph X) (D a : ℝ)
    (c : ForestShape) (b L : ℕ) (hc : c.maxWidth≤b)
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
    let k := ((ForestTop c).mass:ℝ)
    forestHomCollisionMass H G (ForestTop c)≤k*(((b+2:ℕ)^L:ℝ)*(5/(3*a))+k*(4/(H.card:ℝ))) := by
  dsimp only
  intro hOp
  have hd' := fun x hx=>ha.trans_le (hd x hx)
  rw [←Nat.cast_pow]
  exact forest_hom_collision_nearfar_union H G (ForestTop c)
    (fun i=>forestStepBall (forestTemplateNeighbors (ForestTop c)) i L) ((b+2)^L)
    (fun i=>forest_top_ball_card c i b L hc) _ _ (by positivity) (by positivity)
    (fun i j hij _=>forest_actual_pair_collision_bound H G D a c b hc i j hij ha hD hN hd hav
      (fun s hs=>hbranch s (by omega)))
    (fun i j hij hFar=>forest_actual_far_collision_bound H G D c b L hc i j hFar hD hN hd' hav hdeg hbranch
      ω hω hω1 hω' hsmall hOp)

end
end JSP960.CriticalQuery.FixedSample

