module

public import BookPrivateCavitySameMStaticObservedSingleSeed
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def observedSingleSeedBound (V : Type*) [Fintype V] (s : ℕ) : ℝ :=
  (200*Real.exp 4)*singleSeedMomentConst s*Real.sqrt (Fintype.card V)

theorem observedSingleSeedBound_nonneg (V : Type*) [Fintype V] (s : ℕ) :
    0≤observedSingleSeedBound V s := by
  unfold observedSingleSeedBound
  apply mul_nonneg _ (Real.sqrt_nonneg _)
  exact mul_nonneg (by positivity) (singleSeedMomentConst_nonneg s)

noncomputable def staticObservedSingleSeedScore (k d s K : ℕ)
    (x : StaticParityGraphType V k × (Sym2 V→Bool)) : ℝ :=
  ((frozenOneSeedCover (staticCappedKey d x).2.2.2.1 s K (staticCappedKey d x).2.2.1
    d (actualGraphRowParity k (staticCappedKey d x).2.2.1) (decodedRootRows x.1.1)).card:ℝ)

theorem staticObservationCertificate_single_seed {k : ℕ} (hk : k<2) (d s K : ℕ) (hs : 0<s)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) (key : StaticCappedKey V) (H : StaticObservationCertificate k d key) :
    (∑ x∈staticKeyFibre (k:=k) d key, staticObservedSingleSeedScore k d s K x)≤
      observedSingleSeedBound V s*((staticKeyFibre (k:=k) d key).card:ℝ) := by
  classical
  let F := fullExposedEdges H.A H.sym key.1
  let uv := key.2.2.1
  let parity := actualGraphRowParity k uv
  let f (X : RowState V) := ((frozenOneSeedCover F s K uv d parity X).card:ℝ)
  have hE : (∑ x∈staticKeyFibre (k:=k) d key, staticObservedSingleSeedScore k d s K x)=
      ∑ x∈staticKeyFibre (k:=k) d key,f (decodedRootRows x.1.1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hKey : staticCappedKey d x=key := (Finset.mem_filter.mp hx).2
    have hF : F=key.2.2.2.1 := H.exterior
    unfold staticObservedSingleSeedScore f uv parity
    rw [hKey,hF]
  rw [hE,staticObservationCertificate_row_score hk d key H f]
  have hCard := staticObservationCertificate_row_score hk d key H (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hCard
  rw [hCard]
  have h := actual_frozen_single_seed_cover_moment H.A H.sym key.1 H.Base (actualGraphOutsideParity V k)
    d parity H.r uv H.data H.parity hZ hdLo hdHi H.degree H.room H.roomLower s K hs hN
  refine h.trans_eq ?_
  unfold observedSingleSeedBound parity uv
  ring

theorem staticActualCommonSingleSeedMoment {k : ℕ} (hk : k<2) (d s K : ℕ) (hs : 0<s)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (kept : StaticParityGraphType V k × (Sym2 V→Bool)→Bool)
    (hReady : ∀ x,kept x=true → Nonempty (StaticObservationCertificate k d (staticCappedKey d x)))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) :
    (∑ G, min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (∑ b,maskWeight q b*(if kept (G,b) then staticObservedSingleSeedScore k d s K (G,b) else 0)))≤
      observedSingleSeedBound V s := by
  classical
  let vis (key : StaticCappedKey V) := decide (Nonempty (StaticObservationCertificate k d key))
  apply uniformMatchingSection_independent_mask staticGraphEdgeCount P
    (maskWeight q) hP hMass (maskWeight_nonneg q hq hq') (maskWeight_total q)
    (staticCappedKey d) (fun y=>y.2.1) Prod.fst (fun _ _=>rfl) (fun _ _=>rfl)
    kept vis (staticObservedSingleSeedScore k d s K) (observedSingleSeedBound V s)
    (fun _=>Nat.cast_nonneg _) (observedSingleSeedBound_nonneg V s)
  · intro key h
    have H : Nonempty (StaticObservationCertificate k d key) := of_decide_eq_true h
    exact staticObservationCertificate_single_seed hk d s K hs hZ hdLo hdHi hN key (Classical.choice H)
  · intro x hx
    exact decide_eq_true (hReady x hx)

noncomputable def staticTrueSameComponentScore {k : ℕ} (s : ℕ) (G : StaticParityGraphType V k) : ℝ :=
  ((rowSameComponentMarks (parityGraphOutside G) (decodedRootRows G.1)
    (parityGraphOutside_sym G) (parityGraphOutside_loop G) s).card:ℝ)

theorem staticActualCommonSameComponentMoment {k : ℕ} (hk : k<2) (d s K : ℕ) (hs : 0<s) (uv : Bool)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : ((2*s*K:ℕ):ℝ)*q+ε≤1/2)
    (keptGraph : StaticParityGraphType V k→Bool)
    (goodMask : StaticParityGraphType V k→(Sym2 V→Bool)→Bool)
    (hUV : ∀ G,keptGraph G=true → decodedRootBridge G.1=uv)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) (K+1) x w → ¬w.Nodup)
    (hGood : ∀ G,keptGraph G=true →
      weightedTest (maskWeight q) (fun b=> !(goodMask G b))≤ε)
    (hReady : ∀ G b,keptGraph G=true → goodMask G b=true →
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 1≤Fintype.card V) :
    (∑ G, if keptGraph G then
      min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      (staticTrueSameComponentScore s G) else 0)≤2*observedSingleSeedBound V s := by
  classical
  let R := {G : StaticParityGraphType V k // keptGraph G=true}
  let : Fintype R := Subtype.fintype _
  let Q (G : StaticParityGraphType V k) := uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)
  let mass (G : StaticParityGraphType V k) := min (P G) (Q G)
  let H (G : StaticParityGraphType V k) := staticTrueSameComponentScore s G
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && goodMask x.1 x.2
  have haveCert (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) := by
    have ha := Bool.and_eq_true_iff.mp hx
    exact hReady x.1 x.2 ha.1 ha.2
  have hAll := staticActualCommonSingleSeedMoment hk d s (2*s*K) hs P hP hMass q hq hq' kept haveCert
    hZ hdLo hdHi hN
  have hMass' (G : R) : 0≤mass G.1 :=
    le_min (hP _) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hCap (G : R) (b : Sym2 V→Bool) (hb : goodMask G.1 b=true) :
      decodedRootRows G.1.1∈cappedRowStates (fullExposedEdges (parityGraphOutside G.1)
        (parityGraphOutside_sym G.1) b) uv d (actualGraphRowParity k uv) := by
    have HC := (Classical.choice (hReady G.1 b G.2 hb)).cap
    have h := staticCappedKey_cappedRows hk d G.1 b HC
    rw [hUV G.1 G.2] at h
    exact h
  have hFirst := row_single_seed_mask_average
    (G:=R) (fun g=>parityGraphOutside g.1) (fun g=>decodedRootRows g.1.1)
    (fun g=>parityGraphOutside_sym g.1) (fun g=>parityGraphOutside_loop g.1)
    s K d (actualGraphRowParity k uv) hs (fun _=>uv) (fun g=>hNo g.1 g.2)
    (fun g=>mass g.1) hMass' q ε hq hq' hSmall (fun g=>goodMask g.1)
    (fun g=>hGood g.1 g.2) hCap
  change (∑ G, if keptGraph G then mass G*H G else 0)≤_
  rw [←Finset.sum_filter]
  rw [Finset.sum_subtype (p:=fun G=>keptGraph G=true) _ (fun G=>by simp) (fun G=>mass G*H G)]
  refine hFirst.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans (le_of_eq ?_) hAll
  change
    (∑ g : R,mass g.1*(∑ b,maskWeight q b*(if goodMask g.1 b then
      ((frozenOneSeedCover (parityGraphObsExterior g.1 b) s (2*s*K) uv d
        (actualGraphRowParity k uv) (decodedRootRows g.1.1)).card:ℝ) else 0)))=
    ∑ g, mass g*(∑ b,maskWeight q b*(if kept (g,b) then staticObservedSingleSeedScore k d s (2*s*K) (g,b) else 0))
  let score (g : StaticParityGraphType V k) := mass g*(∑ b,maskWeight q b*(if goodMask g b then
      ((frozenOneSeedCover (parityGraphObsExterior g b) s (2*s*K) uv d
        (actualGraphRowParity k uv) (decodedRootRows g.1)).card:ℝ) else 0))
  change (∑ g : R,score g.1)=_
  rw [←Finset.sum_subtype (p:=fun g=>keptGraph g=true)
    (Finset.univ.filter (fun g=>keptGraph g=true)) (fun g=>by simp) score]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro g _
  cases hg : keptGraph g
  · simp [hg,kept]
  · simp only [ite_true,score]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [kept,hg,Bool.true_and,staticObservedSingleSeedScore,staticCappedKey]
    rw [hUV g hg]


theorem actualStaticHost_common_single_seed {k : ℕ} (hk : k<2) (d r s K : ℕ) (hs : 0<s) (uv : Bool)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hUV : ∀ G,keptGraph G=true → decodedRootBridge G.1=uv)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) (K+1) x w → ¬w.Nodup)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r G)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((2*s*K:ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    (∑ G, if keptGraph G then
      min (P G) (uniformMatchingSection staticGraphEdgeCount P (staticGraphEdgeCount G)) *
      staticTrueSameComponentScore s G else 0)≤2*observedSingleSeedBound V s := by
  classical
  have hn : 1≤(Fintype.card V:ℝ) := by exact_mod_cast (show 1≤Fintype.card V by omega)
  have hq : 0≤fixedMaskQ (Fintype.card V) := Real.rpow_nonneg (by linarith) _
  have hq' : fixedMaskQ (Fintype.card V)≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  refine staticActualCommonSameComponentMoment hk d s K hs uv P hP hMass _ _ hq hq' hSmall
    keptGraph actualStaticGoodMask hUV hNo ?_ ?_ hZ hdLo hdHi (by omega)
  · intro G hG
    exact actualStaticGoodMask_bad d r G (hHost G hG) hd hdHi hN hSharp
  · intro G b hG hb
    exact staticActualHostRegime_certificate d r G b (hHost G hG) (of_decide_eq_true hb) hCrops


noncomputable def staticCanonicalComponentTooLarge {k : ℕ} (T : ℝ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ j : V,T≤restrictedComponentSize (rowExclusiveSupport (decodedRootRows G.1))
    (rowXorComp (parityGraphOutside G) (decodedRootRows G.1) (parityGraphOutside_sym G) (parityGraphOutside_loop G)) j)

theorem staticCanonical_large_component_markov {k : ℕ} (s : ℕ) (T : ℝ) (hT : 0<T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool) :
    weightedTest (staticCommonMass P) (fun G=>kept G && staticCanonicalComponentTooLarge T G)≤
      staticCommonGatedMoment P kept (staticTrueSameComponentScore s)/T^(2*s) := by
  classical
  have hMass (G : StaticParityGraphType V k) : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  refine (weightedTest_mono _ hMass _ _ ?_).trans (staticCommonGatedMoment_markov P hP kept
    (staticTrueSameComponentScore s) (fun G _=>Nat.cast_nonneg _) _ (pow_pos hT _))
  intro G hG
  obtain ⟨hK,hB⟩ := Bool.and_eq_true_iff.mp hG
  obtain ⟨j,hj⟩ := of_decide_eq_true hB
  exact Bool.and_eq_true_iff.mpr ⟨hK,decide_eq_true ((pow_le_pow_left₀ hT.le hj _).trans
    (row_same_component_mark_power _ _ _ _ s j))⟩

theorem actualStaticHost_bad_component {k : ℕ} (hk : k<2) (d r s : ℕ) (hs : 0<s) (T : ℝ) (hT : 0<T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hNo : ∀ G,keptGraph G=true → ∀ x w,
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
        (logForestCut (Fintype.card V)+1) x w → ¬w.Nodup)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r G)
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((2*s*logForestCut (Fintype.card V):ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G &&
      staticCanonicalComponentTooLarge T G)≤
      4*observedSingleSeedBound V s/T^(2*s) := by
  classical
  let n := (Fintype.card V:ℝ)
  let B := observedSingleSeedBound V s
  let kr (uv : Bool) (G : StaticParityGraphType V k) :=
    keptGraph G && decide (decodedRootBridge G.1=uv)
  have hKept (uv : Bool) (G : StaticParityGraphType V k) (h : kr uv G=true) :
      keptGraph G=true ∧ decodedRootBridge G.1=uv := by
    have hh := Bool.and_eq_true_iff.mp h
    exact ⟨hh.1,of_decide_eq_true hh.2⟩
  have hb (uv : Bool) : weightedTest (staticCommonMass P)
      (fun G=>kr uv G && staticCanonicalComponentTooLarge T G)≤2*B/T^(2*s) := by
    refine (staticCanonical_large_component_markov s T hT P hP (kr uv)).trans (div_le_div_of_nonneg_right ?_ (pow_nonneg hT.le _))
    exact actualStaticHost_common_single_seed hk d r s (logForestCut n) hs uv P hP hMass (kr uv)
      (fun G hg=>(hKept uv G hg).2) (fun G hg=>hNo G (hKept uv G hg).1)
      (fun G hg=>hHost G (hKept uv G hg).1) hCrops hd hZ hdLo hdHi hN hSharp hSmall
  change weightedTest (staticCommonMass P) (fun G=>keptGraph G && staticCanonicalComponentTooLarge T G)≤_
  have hSplit :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G && staticCanonicalComponentTooLarge T G) =
      weightedTest (staticCommonMass P) (fun G=>kr false G && staticCanonicalComponentTooLarge T G) +
      weightedTest (staticCommonMass P) (fun G=>kr true G && staticCanonicalComponentTooLarge T G) := by
    unfold weightedTest
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro G _
    cases hg : decodedRootBridge G.1 <;> simp [kr,hg]
  rw [hSplit]
  have h := add_le_add (hb false) (hb true)
  refine h.trans_eq ?_
  unfold B
  ring

noncomputable def staticAnyLargeComponent {k : ℕ} (T : ℝ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ p∈allOrderedRootPairs V,
    staticCanonicalComponentTooLarge T (rootPairRelabel G p.1 p.2)=true)

theorem actualStaticHost_allRoot_bad_component {k : ℕ} (hk : k<2) (d r s : ℕ) (hs : 0<s)
    (T : ℝ) (hT : 0<T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hNo : ∀ G,keptGraph G=true→actualAnyRootLongPath (logForestCut (Fintype.card V)+1) G=false)
    (hHost : ∀ (G : StaticParityGraphType V k) (u v : V⊕Bool),keptGraph G=true → u≠v →
      StaticActualHostRegime d r (rootPairRelabel G u v))
    (hCrops : ∀ (A : V→V→Bool) (sym : ∀ x y,A x y=A y x) (b : Sym2 V→Bool)
      (Base : RowState V) (p : Finset V) (d : ℕ),StaticExteriorInput A sym b Base p d →
      ∀ X Y : RowState V,rowPairEligible d X Y → actualCropParityBounds A sym b Base X Y p)
    (hd : 0<d)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hN : 10≤Fintype.card V)
    (hSharp : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2)
    (hSmall : ((2*s*logForestCut (Fintype.card V):ℕ):ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G && staticAnyLargeComponent T G)≤
      4*(Fintype.card V:ℝ)^2*(4*observedSingleSeedBound V s/T^(2*s)) := by
  classical
  let n := (Fintype.card V:ℝ)
  let bad (p : (V⊕Bool)×(V⊕Bool)) (G : StaticParityGraphType V k) :=
    keptGraph G && staticCanonicalComponentTooLarge T (rootPairRelabel G p.1 p.2)
  have hW (G : StaticParityGraphType V k) : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hEach (p : (V⊕Bool)×(V⊕Bool)) (hp : p∈allOrderedRootPairs V) :
      weightedTest (staticCommonMass P) (bad p)≤4*observedSingleSeedBound V s/T^(2*s) := by
    have huv : p.1≠p.2 := (Finset.mem_filter.mp hp).2
    let e := staticRootPerm p.1 p.2
    let E := relabelStaticGraphEquiv (k:=k) e
    let P' := P ∘ E.symm
    let kept (G : StaticParityGraphType V k) := keptGraph (E.symm G)
    let score (G : StaticParityGraphType V k) := kept G && staticCanonicalComponentTooLarge T G
    have ht : (∑ G,P' G)≤1 := (E.symm.sum_comp P).trans_le hMass
    have hHost' (G : StaticParityGraphType V k) (hg : kept G=true) : StaticActualHostRegime d r G := by
      have h := hHost (E.symm G) p.1 p.2 hg huv
      change StaticActualHostRegime d r (E (E.symm G)) at h
      rwa [E.apply_symm_apply] at h
    have hNo' (G : StaticParityGraphType V k) (hg : kept G=true) : ∀ x w,
        IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
          (logForestCut n+1) x w → ¬w.Nodup := by
      intro x w hx hd
      have h : actualRootLongPath (logForestCut n+1) G=true := decide_eq_true ⟨x,w,hx,hd⟩
      have h' : actualRootLongPath (logForestCut n+1) (rootPairRelabel (E.symm G) p.1 p.2)=true := by
        change actualRootLongPath (logForestCut n+1) (E (E.symm G))=true
        rwa [E.apply_symm_apply]
      have hAny : actualAnyRootLongPath (logForestCut n+1) (E.symm G)=true := decide_eq_true ⟨p,hp,h'⟩
      exact Bool.noConfusion ((hNo (E.symm G) hg).symm.trans hAny)
    have h := actualStaticHost_bad_component hk d r s hs T hT P' (fun G=>hP (E.symm G)) ht kept
      hNo' hHost' hCrops hd hZ hdLo hdHi hN hSharp hSmall
    change weightedTest (staticCommonMass P') score≤_ at h
    rw [show P'=P ∘ (relabelStaticGraphEquiv e).symm by rfl,weightedTest_staticCommon_relabel] at h
    refine le_trans (le_of_eq ?_) h
    apply congrArg (weightedTest (staticCommonMass P))
    funext G
    have hh : E.symm (relabelStaticGraph e G)=G := E.symm_apply_apply G
    simp only [bad,score,kept,hh]
    rfl
  refine (weightedTest_mono _ hW _ _ ?_).trans ((weightedTest_union_bound _ hW (allOrderedRootPairs V) bad).trans ?_)
  · intro G hg
    have h' := Bool.and_eq_true_iff.mp hg
    obtain ⟨p,hp,hPath⟩ := of_decide_eq_true h'.2
    exact decide_eq_true ⟨p,hp,Bool.and_eq_true_iff.mpr ⟨h'.1,hPath⟩⟩
  · refine (Finset.sum_le_sum hEach).trans ?_
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (allOrderedRootPairs_card_le (V:=V) (by omega))
      (div_nonneg (mul_nonneg (by norm_num) (observedSingleSeedBound_nonneg V s)) (pow_nonneg hT.le _))

theorem staticActual_allRoot_component_numerics
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1)
    (kept : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→Bool)
    (hMain : ∀ i G,kept i G=true→StaticGlobalMainGate G)
    (hNo : ∀ i G,kept i G=true→actualAnyRootLongPath (logForestCut (Fintype.card (W i))+1) G=false) :
    ∀ᶠ i in atTop,
      weightedTest (staticCommonMass (P i))
        (fun G=>kept i G && staticAnyLargeComponent ((Fintype.card (W i):ℝ)^(1/64:ℝ)) G)≤
        (16*(200*Real.exp 4)*singleSeedMomentConst 128)*(Fintype.card (W i):ℝ)^(-3/2:ℝ) := by
  have hCrop := actual_cropped_parity_all_exteriors_eventually hInf
  filter_upwards [hCrop,hInf.eventually_ge_atTop (20000:ℝ),hInf.eventually fixed_crop_small_eventual,
    hInf.eventually fixed_mask_small_eventual,hInf.eventually (logForestCut_sharp_mask_small 128)] with
    i hCrop hN hSmall hSharp hMask
  let n := (Fintype.card (W i):ℝ)
  have hn : 20000≤Fintype.card (W i) := by exact_mod_cast hN
  have hn0 : 0<n := by linarith
  let d := staticGlobalDegreeCap n
  let r := ⌈(d:ℝ)^2/5⌉₊
  let Γ := StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)
  have hHost (G : Γ) (u v : W i⊕Bool) (hG : kept i G=true) (_ : u≠v) :
      StaticActualHostRegime d r (rootPairRelabel G u v) :=
    staticGlobalMainGate_actualHost G rfl hn hSmall (hMain i G hG) u v
  obtain ⟨hd,hdLo,hdHi⟩ := staticGlobalDegreeCap_bounds n hN
  have hZ : pinActivityCap n≤1/4 := by
    unfold pinActivityCap
    apply (div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr
    have hh := Real.sqrt_le_sqrt (show (100:ℝ)≤n by linarith)
    rw [←show (10:ℝ)^2=100 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh]
  have h := actualStaticHost_allRoot_bad_component (Nat.mod_lt _ (by decide)) d r 128 (by decide)
    (n^(1/64:ℝ)) (Real.rpow_pos_of_pos hn0 _) (P i) (hP i) (hMass i) (kept i) (hNo i)
    hHost hCrop hd hZ hdLo hdHi (by omega) hSharp hMask
  refine h.trans_eq ?_
  unfold observedSingleSeedBound
  change 4*n^2*(4*((200*Real.exp 4)*singleSeedMomentConst 128*Real.sqrt n)/(n^(1/64:ℝ))^(2*128:ℕ)) =
    (16*(200*Real.exp 4)*singleSeedMomentConst 128)*n^(-3/2:ℝ)
  rw [←Real.rpow_natCast (n^(1/64:ℝ)),←Real.rpow_mul hn0.le]
  norm_num
  rw [Real.sqrt_eq_rpow]
  have he : n^(2:ℝ)*n^(1/2:ℝ)=n^(5/2:ℝ) := by
    rw [←Real.rpow_add hn0]; norm_num
  rw [show (-(3/2):ℝ)=5/2-4 by norm_num,Real.rpow_sub hn0]
  rw [←he,Real.rpow_two,show n^(4:ℝ) = n^(4:ℕ) by norm_num]
  simp only [div_eq_mul_inv]
  ring

end JSP960.BookPrivateCavity.SameM
