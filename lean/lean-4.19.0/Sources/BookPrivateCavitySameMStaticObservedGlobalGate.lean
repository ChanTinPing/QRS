module

public import BookPrivateCavitySameMStaticObservedJointGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem parityGraphOutside_apply {k : ℕ} (G : StaticParityGraphType V k) (x y : V) :
    parityGraphOutside G x y=G.1 (Sum.inl x) (Sum.inl y) := by
  have h := pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
  exact congrFun (congrFun h (Sum.inl x)) (Sum.inl y)

omit [DecidableEq V] in
theorem degreeReal_eq_graphVertexDeg (A : V→V→Bool) (x : V) :
    degreeReal A x=(graphVertexDeg A x:ℝ) := by
  unfold degreeReal fullNeighbors graphVertexDeg
  rw [←Finset.sum_filter]
  simp

theorem parityGraphOutside_degree_le {k : ℕ} (G : StaticParityGraphType V k) (x : V) :
    degreeReal (parityGraphOutside G) x≤graphVertexDeg G.1 (Sum.inl x) := by
  rw [degreeReal_eq_graphVertexDeg]
  apply Nat.cast_le.mpr
  unfold graphVertexDeg
  rw [Fintype.sum_sum_type]
  simp_rw [parityGraphOutside_apply]
  omega

theorem allFullHost_parityGraphOutside {k : ℕ} (G : StaticParityGraphType V k) :
    allFullHost (parityGraphOutside G) (parityGraphOutside_sym G)=decodedExterior G.1 G.2.1 := by
  ext e
  simp only [parityGraphOutside,allFullHost,allOffDiagonal,Finset.mem_filter,Finset.mem_univ,true_and,
    outsideGraphOfSet_site,decide_eq_true_eq]
  exact ⟨And.right,fun he=>⟨decodedExterior_loopless G.1 G.2.1 _ he,he⟩⟩

theorem freeFullSites_mk_iff (A : V→V→Bool) (x y : V) :
    Sym2.mk x y∈freeFullSites A ↔ x≠y ∧ ¬∃ z,A x z=true ∧ A y z=true := by
  unfold freeFullSites allOffDiagonal
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Sym2.mk_isDiag_iff]
  have he := physicalEndpoints_spec (Sym2.mk x y)
  change Sym2.mk (physicalU (Sym2.mk x y)) (physicalV (Sym2.mk x y))=Sym2.mk x y at he
  rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [hu,hv]
  · rw [hu,hv]
    simp only [and_comm (a:=A y _=true)]

noncomputable def rootIncidentRoster (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Sym2 (V⊕Bool)) :=
  insert (Sym2.mk (Sum.inr true) (Sum.inr false))
    (((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr true))) ∪
      ((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr false))))

theorem rootIncidentRoster_card_le :
    (rootIncidentRoster V).card≤2*Fintype.card V+1 := by
  unfold rootIncidentRoster
  refine (Finset.card_insert_le _ _).trans ?_
  have hh := Finset.card_union_le
    ((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr true)))
    ((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr false)))
  have ht : ((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr true))).card≤Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  have hf : ((Finset.univ : Finset V).image (fun x=>Sym2.mk (Sum.inl x) (Sum.inr false))).card≤Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  omega

theorem staticFreeSites_delete_two_card {k : ℕ} (G : StaticParityGraphType V k) :
    (freeFullSites G.1).card≤(freeFullSites (parityGraphOutside G)).card+2*Fintype.card V+1 := by
  classical
  let lift : Sym2 V→Sym2 (V⊕Bool) := Sym2.map Sum.inl
  let U := (freeFullSites (parityGraphOutside G)).image lift
  let R := rootIncidentRoster V
  have hSub : freeFullSites G.1⊆U∪R := by
    intro e
    refine Sym2.inductionOn e ?_
    intro x y hxy
    have h := (freeFullSites_mk_iff _ x y).mp hxy
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨Sym2.mk x y,?_,rfl⟩
        refine (freeFullSites_mk_iff _ _ _).mpr ⟨fun hh=>h.1 (congrArg Sum.inl hh),?_⟩
        rintro ⟨z,hx,hy⟩
        exact h.2 ⟨Sum.inl z,(parityGraphOutside_apply G _ _).symm ▸ hx,
          (parityGraphOutside_apply G _ _).symm ▸ hy⟩
      | inr c =>
        apply Finset.mem_union_right
        cases c <;> simp [R,rootIncidentRoster,Finset.mem_image]
    | inr c =>
      cases y with
      | inl y =>
        rw [Sym2.eq_swap]
        apply Finset.mem_union_right
        cases c <;> simp [R,rootIncidentRoster,Finset.mem_image]
      | inr b =>
        apply Finset.mem_union_right
        cases c <;> cases b
        · exact False.elim (h.1 rfl)
        · rw [Sym2.eq_swap]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_self _ _
        · exact False.elim (h.1 rfl)
  have hCard := (Finset.card_le_card hSub).trans (Finset.card_union_le U R)
  have hU : U.card≤(freeFullSites (parityGraphOutside G)).card := Finset.card_image_le
  have hR : R.card≤2*Fintype.card V+1 := rootIncidentRoster_card_le
  omega


theorem staticFreeSites_card_relabel {k : ℕ} (e : Equiv.Perm (V⊕Bool)) (G : StaticParityGraphType V k) :
    (freeFullSites (relabelStaticGraph e G).1).card=(freeFullSites G.1).card := by
  classical
  have he (z : Sym2 (V⊕Bool)) :
      z∈freeFullSites G.1 ↔ sym2Reindex e z∈freeFullSites (relabelStaticGraph e G).1 := by
    refine Sym2.inductionOn z (fun x y=>?_ )
    change Sym2.mk x y∈freeFullSites G.1 ↔ Sym2.mk (e x) (e y)∈freeFullSites (relabelStaticGraph e G).1
    rw [freeFullSites_mk_iff,freeFullSites_mk_iff]
    simp only [relabelStaticGraph,relabelStaticAdjacency,Equiv.symm_apply_apply,ne_eq,Equiv.apply_eq_iff_eq]
    constructor
    · rintro ⟨hne,hZ⟩
      exact ⟨hne,fun ⟨w,hx,hy⟩=>hZ ⟨e.symm w,hx,hy⟩⟩
    · rintro ⟨hne,hZ⟩
      exact ⟨hne,fun ⟨w,hx,hy⟩=>hZ ⟨e w,by simpa using hx,by simpa using hy⟩⟩
  symm
  refine Finset.card_bij (fun z _=>sym2Reindex e z) (fun z hz=>(he z).mp hz) ?_ ?_
  · intro _ _ _ _ hz
    exact (sym2Reindex e).injective hz
  · intro z hz
    refine ⟨(sym2Reindex e).symm z,(he _).mpr ?_,(sym2Reindex e).apply_symm_apply z⟩
    simpa

theorem staticDegreeCap_of_global {k : ℕ} (d : ℕ) (G : StaticParityGraphType V k)
    (h : ∀ x,graphVertexDeg G.1 x≤d) :
    staticDegreeCap d G := by
  intro c
  exact (h _).trans (Nat.le_add_right _ _)

theorem actualGraphOutsideParity_even (k : ℕ) (hK : k=(Fintype.card V+1)%2) :
    (actualGraphOutsideParity V k).card%2=0 := by
  by_cases h : k=1
  · simp [actualGraphOutsideParity,h]
    omega
  · simp [actualGraphOutsideParity,h]

theorem staticActualHostRegime_from_global {k : ℕ} (d : ℕ) (G : StaticParityGraphType V k)
    (hK : k=(Fintype.card V+1)%2) (hN : 20000≤Fintype.card V)
    (hSmall : fixedCropSmall (Fintype.card V))
    (hCap : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hDeg : ∀ x,graphVertexDeg G.1 x≤d)
    (hMlo : (351/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(staticGraphEdgeCount G).val)
    (hMhi : ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ))
    (hF : (3003/10000:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites G.1).card) :
    StaticActualHostRegime d ⌈(d:ℝ)^2/5⌉₊ G := by
  classical
  let n := (Fintype.card V:ℝ)
  let t := Real.sqrt n
  have hn : 20000≤n := by change (20000:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast hN
  have ht2 : t^2=n := Real.sq_sqrt (by linarith)
  have ht : 1≤t := by simpa [t] using Real.sqrt_le_sqrt (show (1:ℝ)≤n by linarith)
  have htHi : 100≤t := by
    have hh : Real.sqrt (10000:ℝ)≤t := Real.sqrt_le_sqrt (by linarith)
    have he : Real.sqrt (10000:ℝ)=100 := by rw [←show (100:ℝ)^2=10000 by norm_num,Real.sqrt_sq_eq_abs]; norm_num
    rw [he] at hh
    exact hh
  have hPow : n^(3/2:ℝ)=n*t := by
    rw [show (3/2:ℝ)=1+(1/2) by norm_num,Real.rpow_add (by linarith : 0<n),Real.rpow_one,←Real.sqrt_eq_rpow]
  have hCap0 : (d:ℝ)≤(18/25:ℝ)*t := hCap
  have hD2 : (d:ℝ)^2≤(324/625:ℝ)*n := by
    have hh := mul_self_le_mul_self (Nat.cast_nonneg d : (0:ℝ)≤d) hCap0
    nlinarith only [hh,ht2]
  have htLin : t≤n/100 := by nlinarith only [mul_nonneg (show 0≤t by linarith) (show 0≤t-100 by linarith),ht2]
  have hRows (c : Bool) : (rowChoice (decodedRootRows G.1).1 (decodedRootRows G.1).2 c).card≤d := by
    have h := hDeg (Sum.inr c)
    have he := pinnedRows_decode_full_graph G.1 G.2.1 G.2.2.1
    rw [←he,pinnedRows_degree_root] at h
    omega
  have htot : (staticGraphEdgeCount G).val=
      (decodedExterior G.1 G.2.1).card+(decodedRootRows G.1).1.card+(decodedRootRows G.1).2.card+
      (if decodedRootBridge G.1 then 1 else 0) := parityGraphObsTotal G
  have hBread : (if decodedRootBridge G.1 then 1 else 0)≤1 := by split <;> omega
  have hCompare : (staticGraphEdgeCount G).val≤(decodedExterior G.1 G.2.1).card+2*d+1 := by
    have h1 := hRows true
    have h2 := hRows false
    simp [rowChoice] at h1 h2
    omega
  have hCmpR : ((staticGraphEdgeCount G).val:ℝ)≤
      ((decodedExterior G.1 G.2.1).card:ℝ)+2*d+1 := by exact_mod_cast hCompare
  have hInside : (decodedExterior G.1 G.2.1).card≤(staticGraphEdgeCount G).val := by omega
  have hInsideR : ((decodedExterior G.1 G.2.1).card:ℝ)≤(staticGraphEdgeCount G).val := by exact_mod_cast hInside
  have hnMargin : 2*(d:ℝ)+1≤(1/1000:ℝ)*(n*t) := by
    have hh := mul_nonneg (show 0≤n/1000-20 by linarith) (show 0≤t by linarith)
    nlinarith only [hh,hCap0,ht]
  have hM : (351/1000:ℝ)*n*t≤(staticGraphEdgeCount G).val := by
    change (351/1000:ℝ)*n^(3/2:ℝ)≤(staticGraphEdgeCount G).val at hMlo
    rw [hPow] at hMlo
    linarith only [hMlo]
  have hMhi' : ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*n*t := by
    change ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*n^(3/2:ℝ) at hMhi
    rw [hPow] at hMhi
    linarith only [hMhi]
  refine ⟨hSmall,?_,staticDegreeCap_of_global d G hDeg,?_,?_,?_,actualGraphOutsideParity_even k hK,?_,?_,?_,?_⟩
  · exact hCap0.trans (by linarith)
  · rw [allFullHost_parityGraphOutside]
    change (35/100:ℝ)*n^(3/2:ℝ)≤_
    rw [hPow]
    linarith only [hCmpR,hnMargin,hM]
  · rw [allFullHost_parityGraphOutside]
    change _≤(36/100:ℝ)*n^(3/2:ℝ)
    rw [hPow]
    have hnt : 0≤n*t := mul_nonneg (by linarith) (by linarith)
    linarith only [hInsideR,hMhi',hnt]
  · have h := staticFreeSites_delete_two_card G
    have hc : ((freeFullSites G.1).card:ℝ)≤((freeFullSites (parityGraphOutside G)).card:ℝ)+2*n+1 := by
      change ((freeFullSites G.1).card:ℝ)≤((freeFullSites (parityGraphOutside G)).card:ℝ)+2*(Fintype.card V:ℝ)+1
      exact_mod_cast h
    have hh := mul_nonneg (show 0≤(3/10000:ℝ)*n-6 by linarith) (show 0≤n by linarith)
    change (3003/10000:ℝ)*n^2≤(freeFullSites G.1).card at hF
    change (3/10:ℝ)*n^2≤_
    nlinarith only [hF,hc,hh,hn]
  · intro x
    exact (parityGraphOutside_degree_le G x).trans (by exact_mod_cast hDeg (Sum.inl x))
  · have hr := (Nat.ceil_lt_add_one (show 0≤(d:ℝ)^2/5 by positivity)).le
    have hGoal : (⌈(d:ℝ)^2/5⌉₊:ℝ)+1+(d:ℝ)^2+3*d≤n := by
      nlinarith only [hr,hD2,hCap0,htLin,hn]
    change (⌈(d:ℝ)^2/5⌉₊:ℝ)+1+(d:ℝ)^2+3*d≤(Fintype.card V:ℝ) at hGoal
    rw [←pow_two d]
    exact_mod_cast hGoal
  · have hh := Nat.le_ceil ((d:ℝ)^2/5)
    linarith only [hh]
  · have hE : ((decodedExterior G.1 G.2.1).card:ℝ)≤parityGraphObsInteriorCount G := by
      exact_mod_cast (show (decodedExterior G.1 G.2.1).card≤parityGraphObsInteriorCount G by
        unfold parityGraphObsInteriorCount; omega)
    have hh : 0≤n*t := mul_nonneg (by linarith) (by linarith)
    have hLo : 2*(d:ℝ)≤parityGraphObsInteriorCount G := by linarith only [hE,hCmpR,hM,hnMargin,hh]
    exact_mod_cast hLo


theorem staticActualHostRegime_all_roots_from_global {k : ℕ} (d : ℕ) (G : StaticParityGraphType V k)
    (hK : k=(Fintype.card V+1)%2) (hN : 20000≤Fintype.card V)
    (hSmall : fixedCropSmall (Fintype.card V))
    (hCap : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hDeg : ∀ x,graphVertexDeg G.1 x≤d)
    (hMlo : (351/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(staticGraphEdgeCount G).val)
    (hMhi : ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ))
    (hF : (3003/10000:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites G.1).card)
    (u v : V⊕Bool) :
    StaticActualHostRegime d ⌈(d:ℝ)^2/5⌉₊ (rootPairRelabel G u v) := by
  unfold rootPairRelabel
  apply staticActualHostRegime_from_global d _ hK hN hSmall hCap
  · intro x
    rw [show (relabelStaticGraph (staticRootPerm u v) G).1=relabelStaticAdjacency (staticRootPerm u v) G.1 by rfl,
      graphVertexDeg_relabel]
    exact hDeg _
  · rw [staticGraphEdgeCount_relabel]
    exact hMlo
  · rw [staticGraphEdgeCount_relabel]
    exact hMhi
  · rw [staticFreeSites_card_relabel]
    exact hF


/-- Gate before any row exposure; its inputs concern only the real terminal graph. -/
structure StaticGlobalMainGate {k : ℕ} (G : StaticParityGraphType V k) : Prop where
  deg : ∀ x,(graphVertexDeg G.1 x:ℝ)≤(143/200:ℝ)*Real.sqrt (Fintype.card V)
  edgesLo : (351/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(staticGraphEdgeCount G).val
  edgesHi : ((staticGraphEdgeCount G).val:ℝ)≤(359/1000:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)
  free : (3003/10000:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites G.1).card

noncomputable def staticGlobalDegreeCap (n : ℝ) : ℕ :=
  ⌊(18/25:ℝ)*Real.sqrt n⌋₊

theorem staticGlobalDegreeCap_bounds (n : ℝ) (hn : 20000≤n) :
    0<staticGlobalDegreeCap n ∧ Real.sqrt n/2≤(staticGlobalDegreeCap n:ℝ) ∧
      (staticGlobalDegreeCap n:ℝ)≤(18/25:ℝ)*Real.sqrt n := by
  have hs : (10:ℝ)≤Real.sqrt n := by
    have h := Real.sqrt_le_sqrt (show (100:ℝ)≤n by linarith)
    rw [←show (10:ℝ)^2=100 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at h
    exact h
  have hz : 0≤(18/25:ℝ)*Real.sqrt n := by positivity
  have hh := Nat.lt_floor_add_one ((18/25:ℝ)*Real.sqrt n)
  have hlo : Real.sqrt n/2≤(staticGlobalDegreeCap n:ℝ) := by
    unfold staticGlobalDegreeCap
    linarith only [hs,hh]
  have hpos : (0:ℝ)<(staticGlobalDegreeCap n:ℝ) := by linarith only [hs,hlo]
  exact ⟨by exact_mod_cast hpos,hlo,Nat.floor_le hz⟩

theorem staticGlobalMainGate_actualHost {k : ℕ} (G : StaticParityGraphType V k)
    (hK : k=(Fintype.card V+1)%2) (hN : 20000≤Fintype.card V)
    (hSmall : fixedCropSmall (Fintype.card V)) (h : StaticGlobalMainGate G) (u v : V⊕Bool) :
    let d := staticGlobalDegreeCap (Fintype.card V)
    StaticActualHostRegime d ⌈(d:ℝ)^2/5⌉₊ (rootPairRelabel G u v) := by
  dsimp only
  have hn : 20000≤(Fintype.card V:ℝ) := by exact_mod_cast hN
  have hD := (staticGlobalDegreeCap_bounds (Fintype.card V) hn).2.2
  apply staticActualHostRegime_all_roots_from_global _ G hK hN hSmall hD _ h.edgesLo h.edgesHi h.free
  intro x
  apply Nat.le_floor
  have h' := h.deg x
  linarith only [h',Real.sqrt_nonneg (Fintype.card V:ℝ)]


omit [Fintype V] [DecidableEq V] in
theorem logForestCut_long_mask_small :
    ∀ᶠ n : ℝ in Filter.atTop, ((logForestCut n+1:ℕ):ℝ)*fixedMaskQ n+
      staticSharpMaskEnvelope n≤1/2 := by
  have hM := logForestCut_mask_growth 1 (by norm_num)
  have hE := staticSharpMaskEnvelope_superpoly 0
  simp only [Real.rpow_zero,one_mul] at hE
  have h := (hM.add hE)
  simp only [add_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    Filter.eventually_ge_atTop (1:ℝ)] with n hn hOne
  have hq : 0≤fixedMaskQ n := Real.rpow_nonneg (by linarith) _
  have hAdd : (↑(logForestCut n+1:ℕ):ℝ) ≤ 1*(logForestCut n:ℝ)+2 := by
    push_cast
    linarith
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hAdd hq) _).trans hn

noncomputable def staticGlobalMainGateB {k : ℕ} (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (StaticGlobalMainGate G)

noncomputable def actualStaticGoodGeometry {k : ℕ} (G : StaticParityGraphType V k) : Bool := by
  classical
  exact staticGlobalMainGateB G && !(actualAnyRootLongPath (logForestCut (Fintype.card V)+1) G ||
    actualAnyRootLargeSus G)

/-- Actual overlap control needs three graph-wide true inputs only. All mask,
completion, root cap, path and susceptibility events are paid internally. -/
theorem actualStatic_bounded_geometry_eventually
    {W : ℕ→Type*} [∀n,Fintype (W n)] [∀n,DecidableEq (W n)]
    (hInf : Filter.Tendsto (fun n => (Fintype.card (W n):ℝ)) Filter.atTop Filter.atTop)
    (P : ∀ n,StaticParityGraphType (W n) ((Fintype.card (W n)+1)%2)→ℝ)
    (hP : ∀ n G,0≤P n G) (hMass : ∀ n,∑ G,P n G≤1) :
    ∀ᶠ i in Filter.atTop, weightedTest (staticCommonMass (P i)) (fun G=> !actualStaticGoodGeometry G)≤
      weightedTest (P i) (fun G=> !staticGlobalMainGateB G)+
      (4*(4*(200*Real.exp 4)*(13/10)))*(Fintype.card (W i):ℝ)^(-61:ℝ)+
        (4*(200*Real.exp 4)*forestMomentConst 384)/(Fintype.card (W i):ℝ) := by
  classical
  have hCrop := actual_cropped_parity_all_exteriors_eventually hInf
  filter_upwards [hCrop,hInf.eventually_ge_atTop (20000:ℝ),hInf.eventually fixed_crop_small_eventual,
    hInf.eventually fixed_mask_small_eventual,hInf.eventually logForestCut_long_mask_small,
    hInf.eventually (logForestCut_sharp_mask_small 384)] with i hCrop hN hSmall hSharp hSPath hSMom
  have hn : 20000≤Fintype.card (W i) := by exact_mod_cast hN
  let d := staticGlobalDegreeCap (Fintype.card (W i))
  let r := ⌈(d:ℝ)^2/5⌉₊
  let kept (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := staticGlobalMainGateB G
  have hHost (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) (u v : W i⊕Bool)
      (hG : kept G=true) (_ : u≠v) : StaticActualHostRegime d r (rootPairRelabel G u v) :=
    staticGlobalMainGate_actualHost G rfl hn hSmall (of_decide_eq_true hG) u v
  obtain ⟨hd,hdLo,hdHi⟩ := staticGlobalDegreeCap_bounds _ hN
  have hZ : pinActivityCap (Fintype.card (W i))≤1/4 := by
    unfold pinActivityCap
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith))).mpr
    have hh := Real.sqrt_le_sqrt (show (100:ℝ)≤(Fintype.card (W i):ℝ) by linarith)
    rw [←show (10:ℝ)^2=100 by norm_num,Real.sqrt_sq_eq_abs,abs_of_nonneg (by norm_num)] at hh
    linarith only [hh]
  have hb := actualStaticHost_combined_bad_geometry (Nat.mod_lt _ (by decide)) d r
    (P i) (hP i) (hMass i) kept hHost hCrop hd hZ hdLo hdHi (by omega) hSharp hSPath hSMom
  have hb' := add_le_add_right hb (weightedTest (P i) (fun G=> !staticGlobalMainGateB G))
  refine le_trans ?_ (by simpa only [add_assoc] using hb')
  unfold weightedTest
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  have hW : 0≤staticCommonMass (P i) G :=
    le_min (hP i G) (uniformMatchingSection_nonneg staticGraphEdgeCount (P i) (hP i) _)
  change (if !(kept G && !(_ || _)) then staticCommonMass (P i) G else 0)≤_
  cases hg : kept G
  · simpa only [show staticGlobalMainGateB G=kept G by rfl,hg,Bool.false_and,Bool.not_false,
      Bool.false_eq_true,ite_false,ite_true,add_zero,staticCommonMass] using
      min_le_left (P i G) (uniformMatchingSection staticGraphEdgeCount (P i) (staticGraphEdgeCount G))
  · simp only [show staticGlobalMainGateB G=kept G by rfl,hg,Bool.true_and,
      Bool.not_not,Bool.not_true,Bool.false_eq_true,ite_false,zero_add]
    exact le_rfl

end JSP960.BookPrivateCavity.SameM
