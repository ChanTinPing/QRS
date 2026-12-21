module

public import BookPrivateCavitySameMStaticObservedFarTrace
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def rowSimplePathRoster (N : V→Finset V) (L : ℕ) : Finset (List V) :=
  (allHostWalk N L).filter List.Nodup

theorem rowSimplePathRoster_mem (N : V→Finset V) (L : ℕ) (w : List V) :
    w∈rowSimplePathRoster N L ↔ (∃ x, IsHostWalkFrom N L x w) ∧ w.Nodup := by
  unfold rowSimplePathRoster allHostWalk
  simp [fixedStartHostWalk_spec]

noncomputable def actualRootSimplePathRoster {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Finset (List V) :=
  rowSimplePathRoster (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) L

noncomputable def frozenSimplePathCover (F : Finset (Sym2 V)) (uv : Bool) (d parity L : ℕ)
    (X : RowState V) : Finset (List V) :=
  ((rootedColoredPath (frozenNeighborhood F) L).filter
    (fun s=>X∈cappedPinnedRows F uv d parity (listAlternatingPins L s))).image Prod.fst

theorem frozenSimplePathCover_card_le (F : Finset (Sym2 V)) (uv : Bool) (d parity L : ℕ)
    (X : RowState V) : ((frozenSimplePathCover F uv d parity L X).card:ℝ)≤
      frozenLongRowScore F uv d parity L X := by
  unfold frozenSimplePathCover frozenLongRowScore
  exact_mod_cast Finset.card_image_le

theorem actualRootSimplePath_mask_average {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 0<L)
    (G : StaticParityGraphType V k) (good : (Sym2 V→Bool)→Bool)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : (L:ℝ)*q+ε≤1/2)
    (hGood : weightedTest (maskWeight q) (fun b=> !good b)≤ε)
    (hCap : ∀ b,good b=true → (staticCappedKey d (G,b)).2.2.2.2=true) :
    ((actualRootSimplePathRoster L G).card:ℝ)≤
      2*∑ b,maskWeight q b*(if good b then staticObservedLongScore k d L (G,b) else 0) := by
  classical
  let A := parityGraphOutside G
  let sy := parityGraphOutside_sym G
  let X := decodedRootRows G.1
  let uv := decodedRootBridge G.1
  let parity := actualGraphRowParity k uv
  let Z := actualRootSimplePathRoster L G
  let cover (b : Sym2 V→Bool) :=
    if good b then frozenSimplePathCover (fullExposedEdges A sy b) uv d parity L X else ∅
  have hSpec (w : List V) (hw : w∈Z) :
      (walkFreezeEdges w).card≤L ∧ ∀ b,good b=true → (∀ e∈walkFreezeEdges w,b e=false)→w∈cover b := by
    obtain ⟨⟨x,hx⟩,hD⟩ := (rowSimplePathRoster_mem (rowXorNeighbors A X) L w).mp hw
    refine ⟨walkFreezeEdges_card_le _ hx,?_⟩
    intro b hg hm
    have hCap' := staticCappedKey_cappedRows hk d G b (hCap b hg)
    obtain ⟨hF,c,hc⟩ := actualRowXorWalk_exact_pins A sy X b uv d parity hL hx hD hm hCap'
    simp only [cover,hg,if_true,frozenSimplePathCover]
    refine Finset.mem_image.mpr ⟨(w,c),Finset.mem_filter.mpr ⟨?_,hc⟩,rfl⟩
    exact Finset.mem_product.mpr ⟨(rowSimplePathRoster_mem _ _ _).mpr ⟨⟨x,hF⟩,hD⟩,Finset.mem_univ _⟩
  have h := retained_roster_card_expectation (G:=Unit) (fun _=>1) (fun _=>zero_le_one)
    (fun _=>Z) (fun _=>cover) (fun _=>good) q ε hq hq' (fun _=>hGood) (fun _=>walkFreezeEdges)
    (fun _ w hw=> (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (hSpec w hw).1) hq) _).trans hSmall)
    (fun _ w hw b hg hm=>(hSpec w hw).2 b hg hm)
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _=>?_)) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (maskWeight_nonneg q hq hq' b)
  cases hb : good b
  · simp [cover,hb]
  · simp only [cover,hb,if_true,staticObservedLongScore,staticCappedKey]
    exact frozenSimplePathCover_card_le _ _ _ _ _ _

theorem actualCommon_root_simple_paths {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 0<L)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (goodMask : StaticParityGraphType V k→(Sym2 V→Bool)→Bool)
    (hReady : ∀ G b,keptGraph G=true → goodMask G b=true →
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))))
    (hSmall : (L:ℝ)*q+ε≤1/2)
    (hGood : ∀ G,keptGraph G=true → weightedTest (maskWeight q) (fun b=> !goodMask G b)≤ε)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    staticCommonGatedMoment P keptGraph (fun G=>((actualRootSimplePathRoster L G).card:ℝ))≤
      2*observedLongPathBound V L := by
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && goodMask x.1 x.2
  have hCert (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) := by
    have hh := Bool.and_eq_true_iff.mp hx
    exact hReady x.1 x.2 hh.1 hh.2
  have h := staticActualCommonLongScore hk d L P hP hMass q hq hq' kept hCert hZ hdLo hdHi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
  unfold staticCommonGatedMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G _
  have hW : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  cases hg : keptGraph G
  · simp [hg,kept]
  · have hCap (b : Sym2 V→Bool) (hb : goodMask G b=true) :
        (staticCappedKey d (G,b)).2.2.2.2=true :=
      (Classical.choice (hReady G b hg hb)).cap
    have hR := actualRootSimplePath_mask_average hk d L hL G (goodMask G) q ε hq hq' hSmall (hGood G hg) hCap
    simp only [hg,if_true,kept,Bool.true_and]
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR.trans_eq (mul_comm _ _)) hW

theorem actualCommon_relabelled_simple_paths {k : ℕ} (hk : k<2) (d r L : ℕ)
    (hL : 0<L) (e : Equiv.Perm (V⊕Bool))
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r (relabelStaticGraph e G))

    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : (L:ℝ)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fun G=>((actualRootSimplePathRoster L (relabelStaticGraph e G)).card:ℝ))≤
      2*observedLongPathBound V L := by
  classical
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  have hn : 1≤n := by change (1:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast (show 1≤Fintype.card V by omega)
  have hq : 0≤q := Real.rpow_nonneg (by linarith) _
  have hq' : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  let E := relabelStaticGraphEquiv (k:=k) e
  let P' := P ∘ E.symm
  let kept (G : StaticParityGraphType V k) := keptGraph (E.symm G)
  have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hMass
  have hHL (G : StaticParityGraphType V k) (hg : kept G=true) : StaticActualHostRegime d r G := by
    have h := hHost (E.symm G) hg
    change StaticActualHostRegime d r (E (E.symm G)) at h
    rwa [E.apply_symm_apply] at h
  have hReady (G : StaticParityGraphType V k) (b : Sym2 V→Bool) (hg : kept G=true)
      (hb : actualStaticGoodMask G b=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))) :=
    staticActualHostRegime_certificate d r G b (hHL G hg) (of_decide_eq_true hb) hCrops
  have h := actualCommon_root_simple_paths hk d L hL P' (fun G=>hP (E.symm G)) ht q
    (staticSharpMaskEnvelope n) hq hq' kept actualStaticGoodMask hReady hSmall
    (fun G hg=>actualStaticGoodMask_bad d r G (hHL G hg) hd hdHi hN hSharp) hZ hdLo hdHi
  unfold staticCommonGatedMoment at *
  let f (G : StaticParityGraphType V k) := if kept G then ((actualRootSimplePathRoster L G).card:ℝ) else 0
  have h' : (∑ G,staticCommonMass P' G*f G)≤2*observedLongPathBound V L := by
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro G _
    cases hg : kept G <;> simp [f,hg]
  rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl,staticCommon_weighted_relabel] at h'
  refine le_trans (le_of_eq ?_) h'
  apply Finset.sum_congr rfl
  intro G _
  have hh : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
  cases hg : keptGraph G <;> simp [f,kept,hh,hg]


theorem fullRootSimplePath_le_row {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (huv : u≠v) (L : ℕ) (hL : 0<L) :
    (rowSimplePathRoster (xorNeighborhood G.1 u v) L).card≤
      (actualRootSimplePathRoster L (rootPairRelabel G u v)).card := by
  classical
  let e := staticRootPerm u v
  let f (w : List (V⊕Bool)) := (w.map e).filterMap dropCanonicalRoots
  have h (w : List (V⊕Bool)) (hw : w∈rowSimplePathRoster (xorNeighborhood G.1 u v) L) :=
    (rowSimplePathRoster_mem _ _ _).mp hw
  have hp (w : List (V⊕Bool)) (hw : w∈rowSimplePathRoster (xorNeighborhood G.1 u v) L) :
      ∃ y : V,(f w).map Sum.inl=w.map e ∧ IsHostWalkFrom
        (rowXorNeighbors (parityGraphOutside (rootPairRelabel G u v))
          (decodedRootRows (rootPairRelabel G u v).1)) L y (f w) := by
    obtain ⟨x,hx⟩ := (h w hw).1
    obtain ⟨y,_,he,hy⟩ := fullXorWalk_project G huv hL hx
    exact ⟨y,he,hy⟩
  apply Finset.card_le_card_of_injOn f
  · intro w hw
    obtain ⟨y,he,hy⟩ := hp w hw
    apply (rowSimplePathRoster_mem _ _ _).mpr
    refine ⟨⟨y,hy⟩,?_⟩
    have hh : ((f w).map Sum.inl).Nodup := he.symm ▸ ((h w hw).2.map e.injective)
    exact hh.of_map
  · intro a ha b hb hab
    obtain ⟨_,ha',_⟩ := hp a ha
    obtain ⟨_,hb',_⟩ := hp b hb
    exact List.map_injective_iff.mpr e.injective (ha'.symm.trans ((congrArg (List.map Sum.inl) hab).trans hb'))

theorem fullRootSimplePath_equal_root_empty {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (u : W) (L : ℕ) (hL : 0<L) :
    (rowSimplePathRoster (xorNeighborhood A u u) L).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext p
  simp only [Finset.not_mem_empty,iff_false]
  intro hp
  obtain ⟨⟨x,hx⟩,_⟩ := (rowSimplePathRoster_mem _ _ _).mp hp
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
  exact (physicalXorPath_start_tip A u u j x p hx).2.2 rfl

noncomputable def fullSimplePathTotal {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : ℝ :=
  ∑ u : V⊕Bool,∑ v : V⊕Bool,((rowSimplePathRoster (xorNeighborhood G.1 u v) L).card:ℝ)

theorem actualCommon_fullSimplePath_budget {k : ℕ} (hk : k<2) (d r L : ℕ) (hL : 0<L)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G u v,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))

    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : (L:ℝ)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fullSimplePathTotal L)≤
      (Fintype.card (V⊕Bool):ℝ)^2*(2*observedLongPathBound V L) := by
  classical
  let C := 2*observedLongPathBound V L
  have hC : 0≤C := mul_nonneg (by norm_num) (observedLongPathBound_nonneg L)
  have hEach (u v : V⊕Bool) :
      staticCommonGatedMoment P keptGraph (fun G=>((rowSimplePathRoster (xorNeighborhood G.1 u v) L).card:ℝ))≤C := by
    by_cases huv : u=v
    · subst v
      simp only [staticCommonGatedMoment,fullRootSimplePath_equal_root_empty _ _ _ hL,
        Nat.cast_zero,mul_zero,ite_self,Finset.sum_const_zero]
      exact hC
    · refine (staticCommonGatedMoment_mono P hP keptGraph _
        (fun G=>((actualRootSimplePathRoster L (rootPairRelabel G u v)).card:ℝ)) ?_).trans ?_
      · intro G _
        change ((rowSimplePathRoster (xorNeighborhood G.1 u v) L).card:ℝ)≤(actualRootSimplePathRoster L (rootPairRelabel G u v)).card
        exact_mod_cast fullRootSimplePath_le_row G huv L hL
      · exact actualCommon_relabelled_simple_paths hk d r L hL (staticRootPerm u v)
          P hP hMass keptGraph (fun G hg=>hHost G u v hg huv) hCrops hd hZ hdLo hdHi
          hN hSharp hSmall
  unfold fullSimplePathTotal
  simp_rw [staticCommonGatedMoment_sum]
  refine le_trans (b:=∑ _u : V⊕Bool,∑ _v : V⊕Bool,C) ?_ ?_
  · exact Finset.sum_le_sum fun u _=>Finset.sum_le_sum fun v _=>hEach u v
  · change (∑ _u : V⊕Bool, ∑ _v : V⊕Bool,C)≤(Fintype.card (V⊕Bool):ℝ)^2*C
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    apply le_of_eq
    ring

theorem actualCommon_fullSimplePath_tail {k : ℕ} (hk : k<2) (d r L K : ℕ) (hL : 0<L)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G u v,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))

    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : (K:ℝ)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fun G=>∑ j∈Finset.Ico L K,fullSimplePathTotal j G)≤
      (Fintype.card (V⊕Bool):ℝ)^2*(4*(200*Real.exp 4)*(Fintype.card V:ℝ)*
        pinActivityCap (Fintype.card V))*((117/125:ℝ)^L/(1-117/125)) := by
  rw [staticCommonGatedMoment_sum]
  apply physical_path_tail_sum _ _ _ (by unfold pinActivityCap; positivity) (by norm_num) (by norm_num)
  intro j hj
  obtain ⟨hLj,hjK⟩ := Finset.mem_Ico.mp hj
  have hSmall' : (j:ℝ)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2 :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hjK.le)
      (Real.rpow_nonneg (by positivity) _)) _).trans hSmall
  refine (actualCommon_fullSimplePath_budget hk d r j (hL.trans_le hLj)
    P hP hMass keptGraph hHost hCrops hd hZ hdLo hdHi hN hSharp hSmall').trans_eq ?_
  unfold observedLongPathBound
  ring

end JSP960.BookPrivateCavity.SameM
