module


public import BookPrivateCavitySameMStaticObservedTrueInputs
public import BookJointSurvivalUniformDeletionTheorem
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.RemovalProcess JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open scoped Topology BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticMaximumCodegree {k : ℕ} (G : StaticParityGraphType V k) : ℕ := by
  classical
  exact (Finset.univ : Finset ((V⊕Bool)×(V⊕Bool))).sup (fun u=>if u.1=u.2 then 0 else
    (Finset.univ.filter (fun z=>G.1 u.1 z=true ∧ G.1 u.2 z=true)).card)

theorem staticFormalCodegreeCap_of_max {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k)
    (hMax : staticMaximumCodegree G≤tinyCodegreeCap (Fintype.card V) L) :
    actualStaticFormalCodegreeCap L G=true := by
  classical
  simp only [actualStaticFormalCodegreeCap,decide_eq_true_eq]
  intro u v hUV
  have h := Finset.le_sup (f:=fun z : (V⊕Bool)×(V⊕Bool)=>if z.1=z.2 then 0 else
    (Finset.univ.filter (fun w=>G.1 z.1 w=true ∧ G.1 z.2 w=true)).card)
    (Finset.mem_univ (u,v))
  exact (by simpa only [hUV,ite_false] using! h : _≤staticMaximumCodegree G).trans hMax

theorem codegreeScale_add_two_le_rpow_eventually (a : ℝ) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop,0<codegreeScale (n+2) ∧
      3*codegreeScale (n+2)≤(n:ℝ)^a := by
  have hC : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCl := ((isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero).comp hC
  have hCp := (tendsto_rpow_atTop ha).comp hC
  have hLg := Real.tendsto_log_atTop.comp hC
  have hLgLg := Real.tendsto_log_atTop.comp hLg
  have hsc := codegreeScale_atTop.comp (tendsto_add_atTop_nat 2)
  have hRate := (hCl.add (hCp.const_div_atTop (Real.log 2))).const_mul (3:ℝ)
  simp only [add_zero,mul_zero] at hRate
  filter_upwards [hC.eventually_ge_atTop (2:ℝ), hLgLg.eventually_ge_atTop (1:ℝ),
    hsc.eventually_gt_atTop (0:ℝ),hRate.eventually_le_const (by norm_num : (0:ℝ)<1)] with
    n hn hLg hsc hSmall
  refine ⟨hsc,?_⟩
  have hne : (0:ℝ)<n := by linarith
  have hLg1 : 0<Real.log n := Real.log_pos (by linarith)
  have hLg2 : Real.log n≤Real.log ((n:ℝ)+2) := Real.log_le_log hne (by linarith)
  have hLg3 : 1≤Real.log (Real.log ((n:ℝ)+2)) := le_trans hLg (Real.log_le_log hLg1 hLg2)
  have hsc' : codegreeScale (n+2)≤Real.log ((n:ℝ)+2) := by
    unfold codegreeScale
    push_cast
    exact div_le_self (hLg1.le.trans hLg2) hLg3
  have hLg4 : Real.log ((n:ℝ)+2)≤Real.log (2*(n:ℝ)) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hne.ne'] at hLg4
  change 3*(Real.log n/(n:ℝ)^a+Real.log 2/(n:ℝ)^a)≤1 at hSmall
  rw [←add_div,←mul_div_assoc] at hSmall
  have h := (div_le_iff₀ (Real.rpow_pos_of_pos hne _)).mp hSmall
  nlinarith only [h,hLg4,hsc']

set_option maxHeartbeats 600000 in
theorem actualFormalCodegreeCap_from_uniform_maximum
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (L : ℕ)
    (hPush : ∀ᶠ i in atTop,weightedTest (P i) (fun G=>decide
      (3≤(staticMaximumCodegree G:ℝ)/codegreeScale (Fintype.card (W i)+2))) ≤
        uniformDeletionMaxErrorProbability 1 (Fintype.card (W i)+2)) :
    Tendsto (fun i=>weightedTest (P i) (fun G=> !actualStaticFormalCodegreeCap L G)) atTop (𝓝 0) := by
  classical
  let α : ℝ := 1/(16*(3*(L:ℝ)+1))
  have hα : 0<α := by dsimp [α]; positivity
  have hCut := hInf.eventually (codegreeScale_add_two_le_rpow_eventually α hα)
  have hU := (uniformDeletion_max_common_neighbours 1 (by norm_num)).comp ((tendsto_add_atTop_nat 2).comp hInf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · filter_upwards with i
    unfold weightedTest
    apply Finset.sum_nonneg
    intro G _
    split
    · exact hP i G
    · exact le_rfl
  · filter_upwards [hCut,hPush] with i hCut hPu
    refine (weightedTest_mono (P i) (hP i) _ _ ?_).trans hPu
    intro G hg
    have hBad : ¬staticMaximumCodegree G≤tinyCodegreeCap (Fintype.card (W i)) L := by
      intro hh
      have hGood := staticFormalCodegreeCap_of_max L G hh
      simp [hGood] at hg
    have hS : 3*codegreeScale (Fintype.card (W i)+2) < (staticMaximumCodegree G:ℝ) := by
      refine lt_of_not_ge fun hh=> hBad ?_
      exact Nat.le_floor (hh.trans hCut.2)
    have hNorm : (3:ℝ)<(staticMaximumCodegree G:ℝ)/codegreeScale (Fintype.card (W i)+2) := (lt_div_iff₀ hCut.1).mpr hS
    exact decide_eq_true hNorm.le

theorem staticMaximumCodegree_le_physical_of_embedding {k N : ℕ}
    (G : StaticParityGraphType V k) (g : Graph)
    (e : (V⊕Bool)↪Fin N)
    (hAdj : ∀ u v,G.1 u v=true→edge (e u).val (e v).val∈g) :
    staticMaximumCodegree G≤maximumCodegree (Finset.range N) g := by
  classical
  unfold staticMaximumCodegree
  apply Finset.sup_le
  rintro ⟨u,v⟩ _
  by_cases huv : u=v
  · simp [huv]
  · simp only [huv,ite_false]
    let A : Finset ℕ := {(e u).val,(e v).val}
    have hUV : (e u).val≠(e v).val := fun h=>huv (e.injective (Fin.ext h))
    have hA : A∈(Finset.range N).powersetCard 2 := by
      apply Finset.mem_powersetCard.mpr
      constructor
      · intro x hx
        simp only [A,Finset.mem_insert,Finset.mem_singleton] at hx
        rcases hx with h|h
        · rw [h]; exact Finset.mem_range.mpr (e u).isLt
        · rw [h]; exact Finset.mem_range.mpr (e v).isLt
      · simp [A,hUV]
    let emb : (V⊕Bool)↪ℕ := ⟨fun x=>(e x).val,fun _ _ h=>e.injective (Fin.ext h)⟩
    let O := (Finset.univ : Finset (V⊕Bool)).filter (fun z=>G.1 u z=true ∧ G.1 v z=true)
    have hCov : O.map emb⊆JSP960.CodegreeMomentAssembly.commonNeighbors (Finset.range N) A
        (fun x y=>edge x y∈g) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hu,hv⟩ := (Finset.mem_filter.mp hz).2
      have hzu : z≠u := by
        intro h; subst z
        exact Bool.noConfusion ((G.2.2.1 u).symm.trans hu)
      have hzv : z≠v := by
        intro h; subst z
        exact Bool.noConfusion ((G.2.2.1 v).symm.trans hv)
      simp only [JSP960.CodegreeMomentAssembly.commonNeighbors,Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (e z).isLt,?_,?_⟩
      · simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨fun h=>hzu (emb.injective h),fun h=>hzv (emb.injective h)⟩
      · intro y hy
        simp only [A,Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with h|h
        · rw [h]; exact hAdj u z hu
        · rw [h]; exact hAdj v z hv
    have hN := Finset.card_le_card hCov
    rw [Finset.card_map] at hN
    refine hN.trans ?_
    unfold maximumCodegree
    exact Finset.le_sup (f:=fun B=>(JSP960.CodegreeMomentAssembly.commonNeighbors (Finset.range N) B
      (fun x y=>edge x y∈g)).card) hA

noncomputable def finitePushMass {X Y : Type*} [Fintype X] (w : X→ℝ) (f : X→Y) (y : Y) : ℝ :=
  ∑ x, @ite ℝ (f x=y) (Classical.propDecidable _) (w x) 0

theorem weightedTest_pushforward_finite {X Y : Type*} [Fintype X] [Fintype Y]
    (w : X→ℝ) (f : X→Y) (p : Y→Bool) :
    weightedTest (finitePushMass w f) p=weightedTest w (fun x=>p (f x)) := by
  classical
  unfold weightedTest finitePushMass
  have he : (∑ y,if p y then ∑ x,if f x=y then w x else 0 else 0) =
      ∑ y,∑ x,if p y then if f x=y then w x else 0 else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    cases h : p y <;> simp
  rw [he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (f x)]
  · simp
  · intro y _ h
    simp [Ne.symm h]
  · exact fun h=>False.elim (h (Finset.mem_univ _))

noncomputable def actualStaticRankPush {k N : ℕ}
    (f : ActualRank (physicalCompleteOffers N)→StaticParityGraphType V k) : StaticParityGraphType V k→ℝ := by
  classical
  exact finitePushMass (fullWeight (actualRankLaw (physicalCompleteOffers N))) f

theorem staticMaximumCodegree_pushforward_prob {k N : ℕ}
    (e : (V⊕Bool)↪Fin N) (f : ActualRank (physicalCompleteOffers N)→StaticParityGraphType V k)
    (hAdj : ∀ r u v,(f r).1 u v=true→
      edge (e u).val (e v).val∈actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r)
    (hs : 0<codegreeScale N)
    (P : StaticParityGraphType V k→ℝ)
    (hP : P=actualStaticRankPush f) :
    weightedTest P (fun G=>decide (3≤(staticMaximumCodegree G:ℝ)/codegreeScale N))≤uniformDeletionMaxErrorProbability 1 N := by
  classical
  rw [hP,actualStaticRankPush,weightedTest_pushforward_finite,uniformDeletionMaxErrorProbability_eq_rank]
  unfold weightedTest
  rw [prob_eq_fullWeight]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : (3:ℝ)≤(staticMaximumCodegree (f r):ℝ)/codegreeScale N
  · have h := staticMaximumCodegree_le_physical_of_embedding (f r)
      (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r) e (hAdj r)
    have hc : (staticMaximumCodegree (f r):ℝ)≤(maximumCodegree (Finset.range N)
      (actualRankTerminal (physicalCompleteOffers N) (physicalCompleteGraph N) r):ℝ) := by exact_mod_cast h
    have h' := div_le_div_of_nonneg_right hc hs.le
    have hh : (1:ℝ)≤|(maximumCodegree (Finset.range N) (actualRankTerminal (physicalCompleteOffers N)
      (physicalCompleteGraph N) r):ℝ)/codegreeScale N-2| := by
      have hR := hr.trans h'
      have hC : (1:ℝ)≤(maximumCodegree (Finset.range N) (actualRankTerminal (physicalCompleteOffers N)
        (physicalCompleteGraph N) r):ℝ)/codegreeScale N-2 := by linarith
      exact hC.trans (le_abs_self _)
    simp [hr,hh,bit]
  · simp only [hr,decide_false,Bool.false_eq_true,ite_false]
    apply mul_nonneg (fullWeight_nonneg _ _)
    unfold bit
    split <;> norm_num

end JSP960.BookPrivateCavity.SameM

