module

public import BookPrivateCavitySameMStaticObservedSimpleTail
public import BookPrivateCavitySameMStaticActualChordWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_no_root_long_path_length {k K : ℕ} (G : StaticParityGraphType V k)
    (hK : 0<K) (hNo : actualAnyRootLongPath K G=false) (u v : V⊕Bool)
    (j : ℕ) (w : List (V⊕Bool)) (hw : w∈allSimpleXorPaths G.1 u v j) : j<K := by
  classical
  by_contra hh
  have hj : K≤j := by omega
  obtain ⟨⟨x,hx⟩,hd⟩ := (physicalXorPath_mem _ _ _ _ _).mp hw
  obtain ⟨p,hp,⟨t,ht⟩⟩ := hostWalk_prefix_length _ hx K hj
  have hd' : p.Nodup := (List.nodup_append.mp (ht.symm ▸ hd)).1
  have huv : u≠v := by
    intro he
    subst v
    have he' := fullRootSimplePath_equal_root_empty G.1 u K hK
    exact Finset.notMem_empty p ((Finset.card_eq_zero.mp he') ▸
      (rowSimplePathRoster_mem _ _ _).mpr ⟨⟨x,hp⟩,hd'⟩)
  obtain ⟨y,_,he,hy⟩ := fullXorWalk_project G huv hK hp
  have hD : (((p.map (staticRootPerm u v)).filterMap dropCanonicalRoots).map Sum.inl).Nodup :=
    he.symm ▸ hd'.map (staticRootPerm u v).injective
  have hPos : actualRootLongPath K (rootPairRelabel G u v)=true := by
    unfold actualRootLongPath
    exact decide_eq_true ⟨y,_,hy,hD.of_map⟩
  unfold actualAnyRootLongPath at hNo
  have hx' : (u,v)∈allOrderedRootPairs V := by simp [allOrderedRootPairs,huv]
  exact (of_decide_eq_false hNo) ⟨(u,v),hx',hPos⟩

theorem tipSign_abs_le_one {W : Type*} (A : W→W→Bool) (u v x : W) :
    |tipSign A u v x|≤1 := by
  cases hu : A u x <;> cases hv : A v x <;> norm_num [tipSign,edgeWeight,hu,hv]

theorem orderedXorPathWeight_abs_le {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (u v : W) (m : ℝ) (w : List W) :
    |orderedXorPathWeight A u v m w|≤
      |m|+((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ) := by
  unfold orderedXorPathWeight tipPairWeight
  dsimp only
  rw [exterior_codegree_card]
  simp only [abs_mul]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) (tipSign_abs_le_one ..)).trans (tipSign_abs_le_one ..)) (abs_nonneg _)).trans ?_
  rw [one_mul]
  simpa [abs_of_nonneg (show (0:ℝ)≤(exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card by positivity),add_comm] using
    (abs_sub_le ((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ) 0 m)

theorem actual_far_path_chords_bounded {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (u v : W) (hs : ∀ x y,A x y=A y x) (L K : ℕ) :
    (∑ j∈Finset.Ico L K,∑ w∈allSimpleXorPaths A u v j,
      ((exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)).card:ℝ))≤
      (fullRootChordTailRoster A u v L K).card := by
  let Y := (Finset.Ico L K).sigma fun j=>
    (allSimpleXorPaths A u v j).sigma fun w=>exteriorWitnessRoster A u v (w.headD u) (w.getLastD v)
  have h : Y.card≤(fullRootChordTailRoster A u v L K).card := by
    let f (a : Σ _ : ℕ, Σ _ : List W,W) : RootChordStamp W :=
      ⟨a.1,a.2.1.headD u,(a.2.1,a.2.2)⟩
    apply Finset.card_le_card_of_injOn f
    · intro a ha
      obtain ⟨hj,ha⟩ := Finset.mem_sigma.mp ha
      obtain ⟨hw,hz⟩ := Finset.mem_sigma.mp ha
      obtain ⟨⟨x,hx⟩,hd⟩ := (physicalXorPath_mem _ _ _ _ _).mp hw
      have hhead := hostWalk_first _ _ _ _ hx u
      have hl := hostWalk_last_default_irrel _ _ _ _ hx
      obtain ⟨hzu,hzv,_,_,hzx,hzy⟩ := (Finset.mem_filter.mp hz).2
      unfold fullRootChordTailRoster
      apply Finset.mem_sigma.mpr
      refine ⟨hj,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨?_,?_⟩⟩⟩
      · exact Finset.mem_product.mpr ⟨(fixedStartHostWalk_spec _ _ _ _).mpr (by simpa only [f,hhead] using hx),by simp [f,hzu,hzv]⟩
      · change a.2.1.Nodup ∧ A (a.2.1.getLastD (a.2.1.headD u)) a.2.2=true ∧ A a.2.2 (a.2.1.headD u)=true
        refine ⟨hd,?_, (hs _ _).symm.trans hzx⟩
        rw [hl _ _]
        exact hzy
    · rintro ⟨j,⟨w,z⟩⟩ _ ⟨j',⟨w',z'⟩⟩ _ h
      simp only [f,Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq] at h ⊢
      exact ⟨h.1,h.2.2.1,h.2.2.2⟩
  unfold Y at h
  simp_rw [Finset.card_sigma] at h
  exact_mod_cast h

theorem actual_far_root_weight_split {k K : ℕ} (G : StaticParityGraphType V k)
    (hK : 0<K) (hNo : actualAnyRootLongPath K G=false) (u v : V⊕Bool)
    (hSym : ∀ x y,G.1 x y=G.1 y x) (hLoop : ∀ x,G.1 x x=false)
    (r : ℕ) (m : ℝ) (hm : |m|≤1) :
    (∑ s∈withinTipPairs G.1 u v (physicalXorComp G.1 u v hSym hLoop) \ xorNearPairs G.1 u v r,
      |globalTipWeight G.1 u v m s|) ≤
      (∑ j∈Finset.Ico (r+1) K,((rowSimplePathRoster (xorNeighborhood G.1 u v) j).card:ℝ)) +
        ((fullRootChordTailRoster G.1 u v (r+1) K).card:ℝ) := by
  refine (actual_far_tip_pair_weight_le_paths G.1 u v hSym hLoop r m).trans ?_
  have hsum :
      (∑ j∈Finset.Ico (r+1) (Fintype.card (V⊕Bool)),∑ w∈allSimpleXorPaths G.1 u v j,
        |orderedXorPathWeight G.1 u v m w|) ≤
      (∑ j∈Finset.Ico (r+1) K,∑ w∈allSimpleXorPaths G.1 u v j,
        |orderedXorPathWeight G.1 u v m w|) := by
    rw [←Finset.sum_filter_add_sum_filter_not (s:=Finset.Ico (r+1) (Fintype.card (V⊕Bool)))
      (p:=fun j=>j<K)]
    have hBad : (∑ j ∈ (Finset.Ico (r+1) (Fintype.card (V⊕Bool))).filter (fun j=>¬ j<K),
      ∑ w ∈ allSimpleXorPaths G.1 u v j,|orderedXorPathWeight G.1 u v m w|)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hE : allSimpleXorPaths G.1 u v j=∅ := by
        ext w
        simp only [Finset.notMem_empty,iff_false]
        intro hw
        exact (Finset.mem_filter.mp hj).2 (actual_no_root_long_path_length G hK hNo u v j w hw)
      simp [hE]
    rw [hBad,add_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1,(Finset.mem_filter.mp hj).2⟩
    · intro j _ _
      exact Finset.sum_nonneg fun w _=>abs_nonneg _
  refine hsum.trans ?_
  have hLocal :
      (∑ j∈Finset.Ico (r+1) K,∑ w∈allSimpleXorPaths G.1 u v j,
        |orderedXorPathWeight G.1 u v m w|) ≤
      (∑ j∈Finset.Ico (r+1) K,∑ w∈allSimpleXorPaths G.1 u v j,
        (1+((exteriorWitnessRoster G.1 u v (w.headD u) (w.getLastD v)).card:ℝ))) :=
    Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun w _=>
      (orderedXorPathWeight_abs_le G.1 u v m w).trans (add_le_add_left hm _)
  refine hLocal.trans ?_
  simp_rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add_right (actual_far_path_chords_bounded G.1 u v hSym (r+1) K) _

theorem actual_far_allRoots_weight_split {k K : ℕ} (G : StaticParityGraphType V k)
    (hK : 0<K) (hNo : actualAnyRootLongPath K G=false)
    (hSym : ∀ x y,G.1 x y=G.1 y x) (hLoop : ∀ x,G.1 x x=false)
    (r : ℕ) (m : ℝ) (hm : |m|≤1) :
    (∑ u : V⊕Bool,∑ v : V⊕Bool,
       ∑ s∈withinTipPairs G.1 u v (physicalXorComp G.1 u v hSym hLoop) \ xorNearPairs G.1 u v r,
      |globalTipWeight G.1 u v m s|) ≤
    (∑ j∈Finset.Ico (r+1) K,fullSimplePathTotal j G) + fullChordTailTotal (r+1) K G := by
  calc
    _ ≤ ∑ u : V⊕Bool,∑ v : V⊕Bool,
      ((∑ j∈Finset.Ico (r+1) K,((rowSimplePathRoster (xorNeighborhood G.1 u v) j).card:ℝ)) +
        ((fullRootChordTailRoster G.1 u v (r+1) K).card:ℝ)) :=
      Finset.sum_le_sum fun u _=>Finset.sum_le_sum fun v _=>
        actual_far_root_weight_split G hK hNo u v hSym hLoop r m hm
    _ = _ := by
      simp_rw [Finset.sum_add_distrib,fullSimplePathTotal,fullChordTailTotal]
      congr 1
      conv_lhs =>
        enter [2,u]
        rw [Finset.sum_comm (t:=Finset.Ico (r+1) K)]
      rw [Finset.sum_comm (t:=Finset.Ico (r+1) K)]

theorem actualCommon_far_weight {k : ℕ} (hk : k<2) (d r L K : ℕ) (hK : 0<K)
    (T : ℝ) (hT : 0≤T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G u v,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))
    (hFullTrace : ∀ G,keptGraph G=true → ∀ j∈Finset.Ico (L+1) K,
      ((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^(j+2)):ℕ):ℝ)≤T*(d:ℝ)^(j+2))
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((K:ℝ)+2)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2)

    (hNo : ∀ G,keptGraph G=true → actualAnyRootLongPath K G=false)
    (hSym : ∀ (G : StaticParityGraphType V k) x y,G.1 x y=G.1 y x)
    (hLoop : ∀ (G : StaticParityGraphType V k) x,G.1 x x=false)
    (m : StaticParityGraphType V k→ℝ) (hm : ∀ G,keptGraph G=true→|m G|≤1) :
    staticCommonGatedMoment P keptGraph (fun G=>
      ∑ u : V⊕Bool,∑ v : V⊕Bool,
       ∑ s∈withinTipPairs G.1 u v (physicalXorComp G.1 u v (hSym G) (hLoop G)) \ xorNearPairs G.1 u v L,
      |globalTipWeight G.1 u v (m G) s|) ≤
      (Fintype.card (V⊕Bool):ℝ)^2*(4*(200*Real.exp 4)*(Fintype.card V:ℝ)*
        pinActivityCap (Fintype.card V))*((117/125:ℝ)^(L+1)/(1-117/125)) +
      ((Fintype.card (V⊕Bool):ℝ)^2*(2*staticChordTailBound (Fintype.card V) d (L+1) T)) := by
  let f := fun G : StaticParityGraphType V k=> ∑ j∈Finset.Ico (L+1) K,fullSimplePathTotal j G
  let g := fullChordTailTotal (L+1) K (k:=k) (V:=V)
  refine (staticCommonGatedMoment_mono P hP keptGraph _ (fun G=>f G+g G) ?_).trans ?_
  · intro G hG
    exact actual_far_allRoots_weight_split G hK (hNo G hG) (hSym G) (hLoop G) L (m G) (hm G hG)
  have hadd : staticCommonGatedMoment P keptGraph (fun G=>f G+g G)=
      staticCommonGatedMoment P keptGraph f + staticCommonGatedMoment P keptGraph g := by
    unfold staticCommonGatedMoment
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    cases keptGraph G <;> simp [mul_add]
  rw [hadd]
  have hSmall' : (K:ℝ)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2 := by
    refine (add_le_add_left (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (by positivity) _)) _).trans hSmall
  exact add_le_add
    (actualCommon_fullSimplePath_tail hk d r (L+1) K (by omega) P hP hMass keptGraph hHost hCrops hd hZ hdLo hdHi hN hSharp hSmall')
    (actualCommon_fullChordTail_budget hk d r (L+1) K (by omega) T hT P hP hMass keptGraph hHost hFullTrace hCrops hd hZ hdLo hdHi hN hSharp hSmall)

end JSP960.BookPrivateCavity.SameM
