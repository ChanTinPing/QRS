module

public import BookPrivateCavitySameMC4Expansion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cycleFold_swap12 (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f b a c d)=cycleFold f :=
  orderedColor_swap_roots f

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_swap23 (a b c d : V) :
    distinctCycle a b c d ↔ distinctCycle a c b d := by
  unfold distinctCycle
  have h : b≠c ↔ c≠b := ⟨Ne.symm,Ne.symm⟩
  rw [h]
  tauto

theorem cycleFold_swap23 (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f a c b d)=cycleFold f := by
  unfold cycleFold
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  simp [distinctCycle_swap23 a c b d]

theorem cycleFold_swap34 (f : V→V→V→V→ℝ) :
    cycleFold (fun a b c d => f a b d c)=cycleFold f := by
  unfold cycleFold
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp [distinctCycle_swap_last a b d c]

theorem cycleFold_full (W : V→V→ℝ) :
    cycleFold (markFull W)=8*signedC4 W := by
  unfold cycleFold markFull signedC4 cycleWeight
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ)≠0)]

theorem cycleFold_path (A : V→V→Bool) (hS : ∀ u v,A u v=A v u) :
    cycleFold (markPath (edgeWeight A))=2*pathThreeCount A := by
  let f := markPath (edgeWeight A)
  calc
    cycleFold f = cycleFold (fun a b c d => f b a c d) := (cycleFold_swap12 f).symm
    _ = cycleFold (fun a b c d => f c a b d) :=
      (cycleFold_swap23 (fun a b c d => f b a c d)).symm
    _ = _ := by
      unfold pathThreeCount
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
      have hw (a b : V) : edgeWeight A a b=edgeWeight A b a := by simp [edgeWeight,hS a b]
      unfold cycleFold f markPath
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [hw x u]
      split
      · ring
      · rfl

theorem cycleFold_opp (W : V→V→ℝ) :
    cycleFold (markOpp W)=8*weightedDisjointPairs W := by
  rw [←cycleFold_swap23 (markOpp W)]
  unfold cycleFold markOpp weightedDisjointPairs
  rw [mul_div_cancel₀ _ (by norm_num : (8:ℝ)≠0)]

theorem cycleFold_adj (A : V→V→Bool) (hS : ∀ u v,A u v=A v u) :
    cycleFold (markWedge (edgeWeight A))=
      2*((Fintype.card V:ℝ)-3)*weightedWedge (edgeWeight A) := by
  let f := markWedge (edgeWeight A)
  calc
    cycleFold f=cycleFold (fun a b c d => f b a c d) := (cycleFold_swap12 f).symm
    _=cycleFold (fun a b c d => f b a d c) :=
      (cycleFold_swap34 (fun a b c d => f b a c d)).symm
    _=cycleFold (fun a b c d => f c a d b) :=
      (cycleFold_swap23 (fun a b c d => f b a d c)).symm
    _=orderedColorSame (edgeWeight A) (fun _ _ _ _ => 1) := by
      unfold cycleFold f markWedge orderedColorSame
      simp only [mul_one]
      have hw (a b : V) : edgeWeight A a b=edgeWeight A b a := by simp [edgeWeight,hS a b]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      simp only [hw x u]
    _=_ := by rw [orderedColorSame_const]; unfold weightedWedge; ring

omit [Fintype V] [DecidableEq V] in
theorem distinctCycle_extend (a b c d : V) :
    distinctCycle a b c d ↔ distinctWedge a b c ∧ d≠a ∧ d≠b ∧ d≠c := by
  unfold distinctCycle distinctWedge
  have h₁ : a≠d ↔ d≠a := ⟨Ne.symm,Ne.symm⟩
  have h₂ : b≠d ↔ d≠b := ⟨Ne.symm,Ne.symm⟩
  have h₃ : c≠d ↔ d≠c := ⟨Ne.symm,Ne.symm⟩
  rw [h₁,h₂,h₃]
  tauto

theorem cycleFold_forget4 (f : V→V→V→ℝ) :
    cycleFold (fun a b c _ => f a b c)=((Fintype.card V:ℝ)-3)*
      (∑ a,∑ b,∑ c, if distinctWedge a b c then f a b c else 0) := by
  unfold cycleFold
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  simp_rw [distinctCycle_extend]
  by_cases hd : distinctWedge a b c
  · simpa only [hd,true_and,ite_true] using sum_const_avoid_three a b c hd (f a b c)
  · simp [hd]

theorem sum_const_avoid_two (u v : V) (h : u≠v) (f : ℝ) :
    (∑ x : V, if x≠u ∧ x≠v then f else 0)=((Fintype.card V:ℝ)-2)*f := by
  have he := sum_exclude_two (fun _ : V => f) u v h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  linarith only [he]

theorem cycleFold_forget3 (f : V→V→ℝ) :
    cycleFold (fun a b _ _ => f a b)=
      ((Fintype.card V:ℝ)-3)*((Fintype.card V:ℝ)-2)*
        (∑ a,∑ b,if a≠b then f a b else 0) := by
  rw [cycleFold_forget4 (fun a b _ => f a b),mul_assoc]
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a≠b
  · simpa [distinctWedge,h,and_comm,ne_comm] using sum_const_avoid_two a b h (f a b)
  · simp [distinctWedge,h]

theorem cycleFold_edge (A : V→V→Bool) (hZ : ∀ x,A x x=false) (hn : 2≤Fintype.card V) :
    let D := ((Fintype.card V:ℝ)-1)*observedDensity A
    cycleFold (markEdge (edgeWeight A))=
      2*((Fintype.card V:ℝ)-2)*((Fintype.card V:ℝ)-3)*c4GraphMean (Fintype.card V) D := by
  dsimp only
  unfold markEdge
  rw [cycleFold_forget3]
  have he (a b : V) : (if a≠b then edgeWeight A a b else 0)=edgeWeight A a b := by
    by_cases h : a=b
    · subst b
      simp [edgeWeight,hZ]
    · rw [ite_eq_left h]
  simp_rw [he]
  change ((Fintype.card V:ℝ)-3)*((Fintype.card V:ℝ)-2)*(∑ a,observedDegree A a)=_
  rw [degree_sum_eq A _ (observedDegree_centered_zero A hn)]
  unfold c4GraphMean
  ring

theorem cycleFold_const :
    cycleFold (fun _ _ _ _ : V => 1) = 8*c4GraphCircles (Fintype.card V) := by
  rw [cycleFold_forget3]
  have h (u : V) : (∑ v : V, if u≠v then (1:ℝ) else 0)=((Fintype.card V:ℝ)-1) := by
    have hp (v : V) : (if u≠v then (1:ℝ) else 0)=1-(if u=v then 1 else 0) := by
      by_cases h : u=v <;> simp [h]
    simp_rw [hp,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  simp_rw [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  unfold c4GraphCircles
  ring

theorem centeredC4_physical_formula (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (hn : 2≤Fintype.card V) :
    let p := observedDensity A
    let D := ((Fintype.card V:ℝ)-1)*p
    signedC4 (centeredAdjacency A p)=c4GraphCenteredCycle (Fintype.card V) p D
      (∑ u,(degreeDelta A D u)^2) (degreeQuad A D) (signedC4 (edgeWeight A)) := by
  dsimp only
  rw [centeredC4_mark_expansion,cycleFold_full,cycleFold_path A hS,cycleFold_adj A hS,
    cycleFold_opp,cycleFold_edge A hZ hn,cycleFold_const,
    pathThree_physical_formula A hZ hS hT hn,weightedWedge_physical_formula A hZ hn,
    weightedDisjoint_physical_formula A hZ hS hn]
  unfold c4GraphCenteredCycle
  ring

/-- Exact comparison of the exposed-root color statistic and the centered four-cycle count
    for a physical triangle-free graph. The density is the graph's own density. -/
theorem physical_color_C4_exact_cancellation (A : V→V→Bool) (hZ : ∀ v,A v v=false)
    (hS : ∀ u v,A u v=A v u) (hT : noTriple A) (hn : 2≤Fintype.card V) :
    let n : ℝ := Fintype.card V
    let p := observedDensity A
    let D := (n-1)*p
    (orderedColorKernel (edgeWeight A)
      (fun u v x y => exteriorCodegree (edgeWeight A) u v x y-(n-4)*p^2))/4
        -4*(n-3)*signedC4 (centeredAdjacency A p)=
        c4StaticBias n p D (∑ u,(degreeDelta A D u)^2) (degreeQuad A D) (degreeRemainder A D) := by
  dsimp only
  have hw (a b : V) : edgeWeight A a b=edgeWeight A b a := by simp [edgeWeight,hS a b]
  rw [full_color_C4_identity _ hw,pathFour_physical_formula A hZ hS hT hn,
    weightedWedge_physical_formula A hZ hn,weightedDisjoint_physical_formula A hZ hS hn,
    centeredC4_physical_formula A hZ hS hT hn]
  let n : ℝ := Fintype.card V
  let p := observedDensity A
  let D := (n-1)*p
  let Vd := ∑ u,(degreeDelta A D u)^2
  have hnR : (2:ℝ)≤n := by dsimp [n]; exact_mod_cast hn
  have hp : D/(n-1)=p := by
    unfold D
    exact mul_div_cancel_left₀ p (by linarith)
  have h := c4Graph_cancellation_exact n D Vd (degreeQuad A D) (degreeRemainder A D)
    (signedC4 (edgeWeight A)) (by linarith)
  dsimp only at h
  rw [hp] at h
  exact h

end JSP960.BookPrivateCavity.SameM
