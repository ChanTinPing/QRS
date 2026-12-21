module

public import BookPrivateCavitySameMStaticObservedSampleAggregate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators
open Reservoir
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

noncomputable local instance (w : (I×Bool)↪(V⊕Bool)) : Fintype (rootOutside w) :=
  @Subtype.fintype _ _ (fun _=>Classical.propDecidable _) _

local instance (w : (I×Bool)↪(V⊕Bool)) : DecidableEq (rootOutside w) := by
  unfold rootOutside; infer_instance

noncomputable def literalBlockCrossMean {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k) : ℝ :=
  let A := blockExterior G.1 w
  let r := blockRow G.1 w
  let C i := literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)
  (∑ i,rowCrossPayoff (C i) (reducedSamplePairWeight A (physicalColorCenter G.1)) (r i))/(Fintype.card I:ℝ)

noncomputable def actualSampleCrossMean {k : ℕ} (w : (I×Bool)↪(V⊕Bool)) (G : StaticParityGraphType V k) : ℝ :=
  (∑ i,physicalPairCross G (w (i,false)) (w (i,true)))/(Fintype.card I:ℝ)

theorem actual_sample_cross_drop_mean {k : ℕ} (G : StaticParityGraphType V k)
    (w : (I×Bool)↪(V⊕Bool)) (hEmpty : ∀ a b,G.1 (w a) (w b)=false)
    (hI : 0<(Fintype.card I:ℝ)) (D : ℝ)
    (hC : ∀ u v,u≠v→(∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤D) :
    |actualSampleCrossMean w G-literalBlockCrossMean w G|≤8*(Fintype.card I:ℝ)*D^2 := by
  let A := blockExterior G.1 w
  let r := blockRow G.1 w
  let C i := literalRowComponent A (r i) (fun x y=>G.2.1 x.1 y.1) (fun x=>G.2.2.1 x.1)
  let f i := physicalPairCross G (w (i,false)) (w (i,true))
  let g i := rowCrossPayoff (C i) (reducedSamplePairWeight A (physicalColorCenter G.1)) (r i)
  change |(∑ i,f i)/(Fintype.card I:ℝ)-(∑ i,g i)/(Fintype.card I:ℝ)|≤_
  rw [←sub_div,abs_div,abs_of_pos hI,←Finset.sum_sub_distrib]
  apply (div_le_iff₀ hI).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun i _=>actual_blockRoot_cross_drop G w hEmpty i D hC)).trans_eq ?_)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  ring

theorem staticCommonGatedMoment_nonnegative {k : ℕ} (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G)
    (kept : StaticParityGraphType V k → Bool) (f : StaticParityGraphType V k → ℝ)
    (hf : ∀ G,kept G=true→0≤f G) :
    0≤staticCommonGatedMoment P kept f := by
  refine (staticCommonGatedMoment_mono P hP kept _ _ hf).trans_eq' ?_
  simp [staticCommonGatedMoment]

theorem staticCommonGatedMass_le_one {k : ℕ} (P : StaticParityGraphType V k → ℝ)
    (hP : ∀ G,0≤P G) (ht : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool) :
    staticCommonGatedMoment P kept (fun _=>1)≤1 := by
  refine (Finset.sum_le_sum (fun G _=>?_)).trans ht
  have h := min_le_left (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G))
  change (if kept G then staticCommonMass P G*1 else 0)≤_
  cases hK : kept G <;> simp [hK,hP,staticCommonMass,h]

theorem staticCommon_literal_cross_empirical_second {k : ℕ} (hk : k<2)
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool)
    (B χ : ℝ) (hB : 0≤B)
    (hKeep : ∀ G,kept G=true→∀ u v,u≠v→CanonicalColourVarianceGate B χ (rootPairRelabel G v u)) :
    staticCommonGatedMoment P kept
      (fun G=>(∑ p : Bool↪(V⊕Bool),(physicalPairCross G (p false) (p true))^2)/(Fintype.card (Bool↪(V⊕Bool)):ℝ))≤
      8*B^2*χ^2 := by
  classical
  let S := Bool↪(V⊕Bool)
  let n := (Fintype.card S:ℝ)
  have hN : 0<n := by
    have h : Nonempty S := ⟨rootBoolPair (Sum.inr false) (Sum.inr true) (by simp)⟩
    change (0:ℝ)<(Fintype.card S:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card S)
  simp_rw [div_eq_inv_mul,staticCommonGatedMoment_mul,staticCommonGatedMoment_sum]
  calc
    _ ≤ n⁻¹*∑ _p : S,8*B^2*χ^2 := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _=>?_) (inv_nonneg.mpr hN.le)
      have hNe : p false≠p true := fun he=>Bool.false_ne_true (p.injective he)
      exact staticCommon_root_cross_second hk P hP hTot kept hNe B χ hB (fun G hG=>hKeep G hG _ _ hNe)
    _ = _ := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      rw [show (Fintype.card S:ℝ)=n by rfl,←mul_assoc,inv_mul_cancel₀ hN.ne',one_mul]

noncomputable def crossSampleWeight {k : ℕ} (P : StaticParityGraphType V k → ℝ)
    (kept : StaticParityGraphType V k → Bool) (ge : StaticParityGraphType V k × Equiv.Perm (V⊕Bool)) : ℝ :=
  (if kept ge.1 then staticCommonMass P ge.1 else 0)*rootSampleMass (V⊕Bool) ge.2

theorem crossSampleWeight_sum {k : ℕ} (P : StaticParityGraphType V k → ℝ)
    (kept : StaticParityGraphType V k → Bool)
    (f : StaticParityGraphType V k → Equiv.Perm (V⊕Bool) → ℝ) :
    (∑ ge,crossSampleWeight P kept ge*(f ge.1 ge.2))=
    staticCommonGatedMoment P kept (fun G=>∑ e,rootSampleMass (V⊕Bool) e*f G e) := by
  rw [Fintype.sum_prod_type]
  unfold staticCommonGatedMoment
  apply Finset.sum_congr rfl
  intro G _
  simp only [crossSampleWeight,mul_assoc,←Finset.mul_sum]
  cases hG : kept G <;> simp [hG]

theorem crossSampleWeight_sum_permutations {k : ℕ} (P : StaticParityGraphType V k → ℝ)
    (kept : StaticParityGraphType V k → Bool)
    (f : StaticParityGraphType V k → Equiv.Perm (V⊕Bool) → ℝ) :
    (∑ ge,crossSampleWeight P kept ge*(f ge.1 ge.2))=
    ∑ e,rootSampleMass (V⊕Bool) e*staticCommonGatedMoment P kept (fun G=>f G e) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  unfold staticCommonGatedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro G _
  cases hG : kept G <;> simp [crossSampleWeight,hG,mul_left_comm,mul_comm]

set_option maxHeartbeats 700000 in
omit [DecidableEq I] in
theorem actualCommon_crossMean_budget {k : ℕ} (hk : k<2)
    (w : (I×Bool)↪(V⊕Bool)) (hI : 0<(Fintype.card I:ℝ))
    (P : StaticParityGraphType V k → ℝ) (hP : ∀ G,0≤P G) (hTot : ∑ G,P G≤1)
    (kept : StaticParityGraphType V k → Bool)
    (D B M χ d : ℝ) (hB : 0≤B) (hM : 0≤M) (hd : 0≤d)
    (hDeg : ∀ G,kept G=true→∀ u,degreeReal G.1 u≤d)
    (hCode : ∀ G,kept G=true→∀ u v,u≠v→
      (∑ z,(if G.1 u z then (1:ℝ) else 0)*(if G.1 v z then 1 else 0))≤D)
    (hLocal : ∀ G,kept G=true→∀ u v,u≠v→CanonicalColourVarianceGate B χ (rootPairRelabel G v u))
    (hBlock : ∀ G,kept G=true→∀ e : Equiv.Perm (V⊕Bool),
      (∀ a b,G.1 (e (w a)) (e (w b))=false)→LiteralBlockVarianceGate (permImageEmbedding e w) B M χ G) :
    staticCommonGatedMoment P kept (fun G=>|physicalRootCrossMean G|) ≤
      Real.sqrt ((8*B^2*χ^2)/(Fintype.card I:ℝ)+(2*B*M^2)^2) +
      8*(Fintype.card I:ℝ)*D^2 +
      Real.sqrt ((Fintype.card (I×Bool):ℝ)^2*(d/((Fintype.card (V⊕Bool):ℝ)-1)))*Real.sqrt (8*B^2*χ^2) := by
  classical
  let Γ := StaticParityGraphType V k
  let Perms := Equiv.Perm (V⊕Bool)
  let m := crossSampleWeight P kept
  let f (z : Γ×Perms) := actualSampleCrossMean (permImageEmbedding z.2 w) z.1
  let g (z : Γ×Perms) := literalBlockCrossMean (permImageEmbedding z.2 w) z.1
  let bad (z : Γ×Perms) := decide (∃ a b : I×Bool,z.1.1 (z.2 (w a)) (z.2 (w b))=true)
  let p := (Fintype.card (I×Bool):ℝ)^2*(d/((Fintype.card (V⊕Bool):ℝ)-1))
  let A := 8*B^2*χ^2
  let C := A/(Fintype.card I:ℝ)+(2*B*M^2)^2
  let Err := 8*(Fintype.card I:ℝ)*D^2
  have hm (z : Γ×Perms) : 0≤m z := by
    apply mul_nonneg _ (by unfold rootSampleMass; positivity)
    split
    · exact le_min (hP _) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
    · exact le_rfl
  have hTotal : ∑ z,m z≤1 := by
    have h := crossSampleWeight_sum P kept (fun _ _=>1)
    simp only [mul_one,rootSampleMass_sum] at h
    exact h.le.trans (staticCommonGatedMass_le_one P hP hTot kept)
  have hJ : staticCommonGatedMoment P kept (fun G=>|physicalRootCrossMean G|)≤∑ z,m z*|f z| := by
    rw [crossSampleWeight_sum P kept (fun G e=>|f (G,e)|)]
    apply staticCommonGatedMoment_mono P hP kept
    intro G _
    let y (p : Bool↪(V⊕Bool)) := physicalPairCross G (p false) (p true)
    have he := root_sample_uniform_first w y hI
    change (∑ e,rootSampleMass (V⊕Bool) e*f (G,e))=physicalRootCrossMean G at he
    rw [←he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun e _=>by rw [abs_mul,abs_of_nonneg (by unfold rootSampleMass; positivity)])
  have hBad : (∑ z,if bad z then m z else 0)≤p := by
    have hE : (∑ z,if bad z then m z else 0)=
        ∑ z,m z*(if bad z then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro z _
      cases bad z <;> simp
    rw [hE,crossSampleWeight_sum P kept (fun G e=>if bad (G,e) then (1:ℝ) else 0)]
    refine (staticCommonGatedMoment_mono P hP kept _ (fun _=>p) ?_).trans ?_
    · intro G hG
      have h := sampled_root_internal_edge_bound G.1 w G.2.2.1
        (by simp [Fintype.card_sum]) d hd (hDeg G hG)
      unfold weightedTest at h
      refine (le_of_eq ?_).trans h
      apply Finset.sum_congr rfl
      intro e _
      unfold bad
      split <;> simp
    · have he : (fun _ : Γ=>p)=(fun _=>p*(1:ℝ)) := by funext; simp
      rw [he,staticCommonGatedMoment_mul]
      apply mul_le_of_le_one_right _ (staticCommonGatedMass_le_one P hP hTot kept)
      unfold p
      have hN : (2:ℝ)≤(Fintype.card (V⊕Bool):ℝ) := by simp [Fintype.card_sum]
      exact mul_nonneg (sq_nonneg _) (div_nonneg hd (by linarith))
  have hF : (∑ z,m z*(f z)^2)≤A := by
    rw [crossSampleWeight_sum P kept (fun G e=>(f (G,e))^2)]
    refine (staticCommonGatedMoment_mono P hP kept _ _ ?_).trans
      (staticCommon_literal_cross_empirical_second hk P hP hTot kept B χ hB hLocal)
    intro G _
    exact root_sample_uniform_second w (fun p=>physicalPairCross G (p false) (p true)) hI
  have hG : (∑ z,if bad z then 0 else m z*(g z)^2)≤C := by
    have hE : (∑ z,if bad z then 0 else m z*(g z)^2)=
        ∑ z,m z*(if bad z then (0:ℝ) else (g z)^2) := by
      apply Finset.sum_congr rfl
      intro z _
      cases bad z <;> simp
    rw [hE,crossSampleWeight_sum_permutations P kept (fun G e=>if bad (G,e) then (0:ℝ) else (g (G,e))^2)]
    refine (Finset.sum_le_sum (g:=fun e=>rootSampleMass (V⊕Bool) e*C) (fun e _=>?_)).trans_eq ?_
    · let K (G : Γ) := kept G && !bad (G,e)
      have hK (G : Γ) (hG : K G=true) : LiteralBlockVarianceGate (permImageEmbedding e w) B M χ G := by
        have hh := Bool.and_eq_true_iff.mp hG
        apply hBlock G hh.1 e
        have hl : bad (G,e)=false := by simpa using hh.2
        intro a b
        by_cases he : G.1 (e (w a)) (e (w b))=true
        · exact Bool.noConfusion (hl.symm.trans (decide_eq_true ⟨a,b,he⟩))
        · simpa using he
      have h := staticCommon_literal_block_second (permImageEmbedding e w) B M χ hB hM hI P hP hTot K hK
      apply mul_le_mul_of_nonneg_left _ (by unfold rootSampleMass; positivity)
      refine (le_of_eq ?_).trans h
      unfold staticCommonGatedMoment
      apply Finset.sum_congr rfl
      intro G _
      cases h1 : kept G <;> cases h2 : bad (G,e) <;> simp [K,h1,h2,g,literalBlockCrossSquare,literalBlockCrossMean]
    · rw [←Finset.sum_mul,rootSampleMass_sum,one_mul]
  -- Outside the graph gate the product weight is zero, so replace its reduced
  -- score by the actual score only there to obtain a pointwise drop bound.
  let g' (z : Γ×Perms) := if kept z.1 then g z else f z
  have hG' : (∑ z,if bad z then 0 else m z*(g' z)^2)≤C := by
    refine (le_of_eq (Finset.sum_congr rfl (fun z _=>?_))).trans hG
    cases h : kept z.1
    · simp [g',h,m,crossSampleWeight]
    · simp [g',h]
  have hDrop (z : Γ×Perms) (hZ : bad z=false) : |f z-g' z|≤Err := by
    cases h : kept z.1
    · simp [g',h,Err]
      positivity
    · simp only [g',h,if_true]
      obtain ⟨G,e⟩ := z
      have hEmpty : ∀ a b,G.1 (e (w a)) (e (w b))=false := by
        intro a b
        by_cases he : G.1 (e (w a)) (e (w b))=true
        · exact Bool.noConfusion (hZ.symm.trans (decide_eq_true ⟨a,b,he⟩))
        · simpa using he
      exact actual_sample_cross_drop_mean G (permImageEmbedding e w) hEmpty hI D (hCode G h)
  exact hJ.trans (finite_weighted_sample_split m f g' hm hTotal bad p A C Err (by unfold Err; positivity)
    hBad hF hG' hDrop)

end JSP960.BookPrivateCavity.SameM
