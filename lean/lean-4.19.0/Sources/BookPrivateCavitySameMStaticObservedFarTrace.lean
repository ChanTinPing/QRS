module

public import BookPrivateCavitySameMStaticObservedFarChord
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem closed_walk_count_le_of_neighbor_injection {W : Type*} [DecidableEq W]
    (f : V→W) (hf : Function.Injective f) (N : V→Finset V) (M : W→Finset W)
    (hMap : ∀ x y,y∈N x→f y∈M (f x)) (k : ℕ) (x : V) :
    (frozenClosedWalk N k x).card≤(frozenClosedWalk M k (f x)).card := by
  apply Finset.card_le_card_of_injOn (List.map f)
  · intro w hw
    obtain ⟨hW,hLast⟩ := Finset.mem_filter.mp hw
    have hW' := (fixedStartHostWalk_spec _ _ _ _).mp hW
    exact Finset.mem_filter.mpr ⟨(fixedStartHostWalk_spec _ _ _ _).mpr (hostWalk_map_of_neighbors f N M hMap hW'),
      by rw [List.getLast?_map,hLast]; rfl⟩
  · intro a _ b _ h
    exact List.map_injective_iff.mpr hf h

theorem natural_trace_le_of_neighbor_injection {W : Type*} [Fintype W] [DecidableEq W]
    (f : V→W) (hf : Function.Injective f) (N : V→Finset V) (M : W→Finset W)
    (hMap : ∀ x y,y∈N x→f y∈M (f x)) (k : ℕ) :
    Matrix.trace (frozenAdjMatrix N ^ k)≤Matrix.trace (frozenAdjMatrix M ^ k) := by
  rw [←frozenClosedWalk_count_trace,←frozenClosedWalk_count_trace]
  refine (Finset.sum_le_sum (g:=fun x=>(frozenClosedWalk M k (f x)).card)
    (fun x _=>closed_walk_count_le_of_neighbor_injection f hf N M hMap k x)).trans ?_
  rw [←Finset.sum_image (s:=(Finset.univ : Finset V))
    (g:=f) (f:=fun x=>(frozenClosedWalk M k x).card) (fun x _ y _ h=>hf h)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem visibleChordTrace_le_full_host {k : ℕ} (G : StaticParityGraphType V k)
    (e : Equiv.Perm (V⊕Bool)) (b : Sym2 V→Bool) (d L K : ℕ) (T : ℝ)
    (hTrace : ∀ j∈Finset.Ico L K,((Matrix.trace (frozenAdjMatrix (fullNeighbors G.1)^(j+2)):ℕ):ℝ)≤
      T*(d:ℝ)^(j+2)) :
    StaticVisibleChordTrace d L K T (staticCappedKey d (relabelStaticGraph e G,b)) := by
  intro j hj
  let A := parityGraphOutside (relabelStaticGraph e G)
  let sym := parityGraphOutside_sym (relabelStaticGraph e G)
  let F := fullExposedEdges A sym b
  let f (x : V) := e.symm (Sum.inl x)
  have hf : Function.Injective f := e.symm.injective.comp Sum.inl_injective
  have hMap (x y : V) (hy : y∈frozenNeighborhood F x) : f y∈fullNeighbors G.1 (f x) := by
    have hE : Sym2.mk (x,y)∈fullExposedEdges A sym b := (Finset.mem_filter.mp hy).2
    have h : A x y=true := (Finset.mem_filter.mp hE).2.1
    unfold A at h
    rw [parityGraphOutside_apply] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have h := natural_trace_le_of_neighbor_injection f hf (frozenNeighborhood F) (fullNeighbors G.1) hMap (j+2)
  exact (show ((Matrix.trace (frozenAdjMatrix (frozenNeighborhood F)^(j+2)):ℕ):ℝ)≤_
    by exact_mod_cast h).trans (hTrace j hj)


theorem actualCommon_relabelled_chord_tail {k : ℕ} (hk : k<2) (d r L K : ℕ)
    (hL : 0<L) (T : ℝ) (hT : 0≤T) (e : Equiv.Perm (V⊕Bool))
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G,keptGraph G=true → StaticActualHostRegime d r (relabelStaticGraph e G))
    (hFullTrace : ∀ G,keptGraph G=true → ∀ j∈Finset.Ico L K,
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
    (hSmall : ((K:ℝ)+2)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fun G=>((actualRootChordTailRoster L K (relabelStaticGraph e G)).card:ℝ))≤
      2*staticChordTailBound (Fintype.card V) d L T := by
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
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))) ∧
        StaticVisibleChordTrace d L K T (staticCappedKey d (G,b)) := by
    refine ⟨staticActualHostRegime_certificate d r G b (hHL G hg) (of_decide_eq_true hb) hCrops,?_⟩
    have h := visibleChordTrace_le_full_host (E.symm G) e b d L K T (hFullTrace (E.symm G) hg)
    change StaticVisibleChordTrace d L K T (staticCappedKey d (E (E.symm G),b)) at h
    rwa [E.apply_symm_apply] at h
  have h := actualCommon_root_chord_tail hk d L K hL T hT P' (fun G=>hP (E.symm G)) ht q
    (staticSharpMaskEnvelope n) hq hq' kept actualStaticGoodMask hReady hSmall
    (fun G hg=>actualStaticGoodMask_bad d r G (hHL G hg) hd hdHi hN hSharp) hZ hdLo hdHi
  unfold staticCommonGatedMoment at *
  let f (G : StaticParityGraphType V k) := if kept G then ((actualRootChordTailRoster L K G).card:ℝ) else 0
  have h' : (∑ G,staticCommonMass P' G*f G)≤2*staticChordTailBound n d L T := by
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


theorem fullXorWalk_project {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (huv : u≠v) {L : ℕ} (hL : 0<L) {x : V⊕Bool} {w : List (V⊕Bool)}
    (hw : IsHostWalkFrom (xorNeighborhood G.1 u v) L x w) :
    let e := staticRootPerm u v
    let H := rootPairRelabel G u v
    let t := (w.map e).filterMap dropCanonicalRoots
    ∃ y : V,e x=Sum.inl y ∧ t.map Sum.inl=w.map e ∧
      IsHostWalkFrom (rowXorNeighbors (parityGraphOutside H) (decodedRootRows H.1)) L y t := by
  let e := staticRootPerm u v
  let H := rootPairRelabel G u v
  let N := xorNeighborhood H.1 (Sum.inr true) (Sum.inr false)
  have hw' : IsHostWalkFrom N L (e x) (w.map e) := hostWalk_map_of_neighbors e _ _
    (rootPairRelabel_xorNeighbor_map G huv) hw
  have hTip : xorTip H.1 (Sum.inr true) (Sum.inr false) (e x) := by
    cases L with
    | zero => omega
    | succ L => exact physicalXorPath_start_tip H.1 _ _ L _ _ hw'
  cases hx : e x with
  | inr b =>
    rw [hx] at hTip
    cases b
    · exact False.elim (hTip.2.1 rfl)
    · exact False.elim (hTip.1 rfl)
  | inl y =>
    rw [hx] at hw'
    obtain ⟨p,hp,hpW⟩ := parityCanonical_xorWalk_project H hw'
    have hh : p=(w.map e).filterMap dropCanonicalRoots := by rw [←hp,dropCanonicalRoots_map]
    exact ⟨y,hx,hh ▸ hp,hh ▸ hpW⟩

omit [Fintype V] in
theorem rootRelabel_outside_label {u v z : V⊕Bool} (huv : u≠v) (hU : z≠u) (hV : z≠v) :
    ∃ q : V,staticRootPerm u v z=Sum.inl q := by
  cases h : staticRootPerm u v z with
  | inl q => exact ⟨q,rfl⟩
  | inr b =>
    cases b
    · exact False.elim (hV ((staticRootPerm u v).injective (h.trans (staticRootPerm_second u v).symm)))
    · exact False.elim (hU ((staticRootPerm u v).injective (h.trans (staticRootPerm_first huv).symm)))

theorem rootRelabel_outside_edge {k : ℕ} (G : StaticParityGraphType V k)
    (u v : V⊕Bool) (x y : V) (a b : V⊕Bool)
    (ha : staticRootPerm u v a=Sum.inl x) (hb : staticRootPerm u v b=Sum.inl y) :
    parityGraphOutside (rootPairRelabel G u v) x y=G.1 a b := by
  rw [parityGraphOutside_apply,←ha,←hb]
  change G.1 ((staticRootPerm u v).symm (staticRootPerm u v a))
    ((staticRootPerm u v).symm (staticRootPerm u v b))=G.1 a b
  simp

noncomputable def fullRootChordTailRoster {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (u v : W) (L K : ℕ) : Finset (RootChordStamp W) :=
  (Finset.Ico L K).sigma (fun j=>Finset.univ.sigma (fun x=>
    ((fixedStartHostWalk (xorNeighborhood A u v) j x) ×ˢ (Finset.univ.erase u).erase v).filter
      (fun p=>p.1.Nodup ∧ A (p.1.getLastD x) p.2=true ∧ A p.2 x=true)))

theorem fullRootChordTail_le_row_chord_tail {k : ℕ} (G : StaticParityGraphType V k)
    {u v : V⊕Bool} (huv : u≠v) (L K : ℕ) (hL : 0<L) (deflt : V) :
    (fullRootChordTailRoster G.1 u v L K).card≤
      (actualRootChordTailRoster L K (rootPairRelabel G u v)).card := by
  classical
  let e := staticRootPerm u v
  let H := rootPairRelabel G u v
  let f (p : RootChordStamp (V⊕Bool)) : RootChordStamp V :=
    ⟨p.1,(dropCanonicalRoots (e p.2.1)).getD deflt,
      (p.2.2.1.map e).filterMap dropCanonicalRoots,(dropCanonicalRoots (e p.2.2.2)).getD deflt⟩
  have hF (p : RootChordStamp (V⊕Bool)) (hp : p∈fullRootChordTailRoster G.1 u v L K) :
      e p.2.1=Sum.inl ((f p).2.1) ∧ e p.2.2.2=Sum.inl ((f p).2.2.2) ∧
      ((f p).2.2.1).map Sum.inl=p.2.2.1.map e ∧ f p∈actualRootChordTailRoster L K H := by
    rcases p with ⟨j,x,w,z⟩
    obtain ⟨hj,hr⟩ := Finset.mem_sigma.mp hp
    obtain ⟨_,hC⟩ := Finset.mem_sigma.mp hr
    obtain ⟨hR,hND,hAz,hAx⟩ := Finset.mem_filter.mp hC
    obtain ⟨hW,hZ⟩ := Finset.mem_product.mp hR
    have hZU : z≠u := (Finset.mem_erase.mp (Finset.mem_erase.mp hZ).2).1
    have hZV : z≠v := (Finset.mem_erase.mp hZ).1
    have hw := (fixedStartHostWalk_spec _ _ _ _).mp hW
    have hp' : 0<j := hL.trans_le (Finset.mem_Ico.mp hj).1
    obtain ⟨y,hy,hMap,hY⟩ := fullXorWalk_project G huv hp' hw
    obtain ⟨q,hq⟩ := rootRelabel_outside_label huv hZU hZV
    let t := (w.map e).filterMap dropCanonicalRoots
    have hf : f ⟨j,x,w,z⟩=⟨j,y,t,q⟩ := by
      unfold f
      change (⟨j,(dropCanonicalRoots (e x)).getD deflt,t,(dropCanonicalRoots (e z)).getD deflt⟩ :
        RootChordStamp V)=_
      rw [hy,hq]
      rfl
    rw [hf]
    refine ⟨hy,hq,hMap,Finset.mem_sigma.mpr ⟨hj,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,?_⟩⟩⟩
    have hLast : e (w.getLastD x)=Sum.inl (t.getLastD y) := by
      have h₁ : (w.map e).getLastD (e x)=e (w.getLastD x) := by rw [List.getLastD_map]
      have h₂ : (t.map Sum.inl).getLastD (e x)=Sum.inl (t.getLastD y) := by rw [hy,List.getLastD_map]
      exact h₁.symm.trans ((congrArg (fun s : List (V⊕Bool)=>s.getLastD (e x)) hMap.symm).trans h₂)
    have htD : t.Nodup := List.Nodup.of_map Sum.inl (hMap.symm ▸ hND.map e.injective)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(fixedStartHostWalk_spec _ _ _ _).mpr hY,Finset.mem_univ _⟩,htD,?_,?_⟩
    · exact (rootRelabel_outside_edge G u v _ _ _ _ hLast hq).trans hAz
    · exact (rootRelabel_outside_edge G u v _ _ _ _ hq hy).trans hAx
  refine Finset.card_le_card_of_injOn f (fun p hp=>(hF p hp).2.2.2) ?_
  intro p hp p' hp' h
  have h₁ := hF p hp
  have h₂ := hF p' hp'
  have hj : p.1=p'.1 := congrArg (fun q : RootChordStamp V=>q.1) h
  have hx : p.2.1=p'.2.1 := e.injective (h₁.1.trans
    ((congrArg (fun q : RootChordStamp V=>Sum.inl q.2.1) h).trans h₂.1.symm))
  have hz : p.2.2.2=p'.2.2.2 := e.injective (h₁.2.1.trans
    ((congrArg (fun q : RootChordStamp V=>Sum.inl q.2.2.2) h).trans h₂.2.1.symm))
  have hw : p.2.2.1=p'.2.2.1 := List.map_injective_iff.mpr e.injective (h₁.2.2.1.symm.trans
    ((congrArg (fun q : RootChordStamp V=>q.2.2.1.map Sum.inl) h).trans h₂.2.2.1))
  exact Sigma.ext hj (heq_of_eq (Sigma.ext hx (heq_of_eq (Prod.ext hw hz))))


theorem fullRootChordTail_equal_root_empty {W : Type*} [Fintype W] [DecidableEq W]
    (A : W→W→Bool) (u : W) (L K : ℕ) (hL : 0<L) :
    (fullRootChordTailRoster A u u L K).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext p
  simp only [Finset.not_mem_empty,iff_false]
  intro hp
  obtain ⟨hj,ht⟩ := Finset.mem_sigma.mp hp
  have hX := (Finset.mem_sigma.mp ht).2
  have hW := (fixedStartHostWalk_spec _ _ _ _).mp
    (Finset.mem_product.mp (Finset.mem_filter.mp hX).1).1
  have hjpos : 0<p.1 := hL.trans_le (Finset.mem_Ico.mp hj).1
  have hTip : xorTip A u u p.2.1 := by
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos) with ⟨j,hj⟩
    rw [hj] at hW
    exact physicalXorPath_start_tip A u u j _ _ hW
  exact hTip.2.2 rfl

noncomputable def fullChordTailTotal {k : ℕ} (L K : ℕ) (G : StaticParityGraphType V k) : ℝ :=
  ∑ u : V⊕Bool,∑ v : V⊕Bool,((fullRootChordTailRoster G.1 u v L K).card:ℝ)

theorem actualCommon_fullChordTail_budget {k : ℕ} (hk : k<2) (d r L K : ℕ) (hL : 0<L)
    (T : ℝ) (hT : 0≤T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (hHost : ∀ G u v,keptGraph G=true → u≠v → StaticActualHostRegime d r (rootPairRelabel G u v))
    (hFullTrace : ∀ G,keptGraph G=true → ∀ j∈Finset.Ico L K,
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
    (hSmall : ((K:ℝ)+2)*fixedMaskQ (Fintype.card V) + staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    staticCommonGatedMoment P keptGraph (fullChordTailTotal L K)≤
      (Fintype.card (V⊕Bool):ℝ)^2*(2*staticChordTailBound (Fintype.card V) d L T) := by
  classical
  let C := 2*staticChordTailBound (Fintype.card V) d L T
  have hC : 0≤C := mul_nonneg (by norm_num) (staticChordTailBound_nonneg _ _ _ _ hT)
  let deflt : V := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0<Fintype.card V))
  have hEach (u v : V⊕Bool) :
      staticCommonGatedMoment P keptGraph (fun G=>((fullRootChordTailRoster G.1 u v L K).card:ℝ))≤C := by
    by_cases huv : u=v
    · subst v
      simp only [staticCommonGatedMoment,fullRootChordTail_equal_root_empty _ _ _ _ hL,
        Nat.cast_zero,mul_zero,ite_self,Finset.sum_const_zero]
      exact hC
    · refine (staticCommonGatedMoment_mono P hP keptGraph _
        (fun G=>((actualRootChordTailRoster L K (rootPairRelabel G u v)).card:ℝ)) ?_).trans ?_
      · intro G _
        change ((fullRootChordTailRoster G.1 u v L K).card:ℝ)≤(actualRootChordTailRoster L K (rootPairRelabel G u v)).card
        exact_mod_cast fullRootChordTail_le_row_chord_tail G huv L K hL deflt
      · exact actualCommon_relabelled_chord_tail hk d r L K hL T hT (staticRootPerm u v)
          P hP hMass keptGraph (fun G hg=>hHost G u v hg huv) hFullTrace hCrops hd hZ hdLo hdHi
          hN hSharp hSmall
  unfold fullChordTailTotal
  simp_rw [staticCommonGatedMoment_sum]
  refine le_trans (b:=∑ _u : V⊕Bool,∑ _v : V⊕Bool,C) ?_ ?_
  · exact Finset.sum_le_sum fun u _=>Finset.sum_le_sum fun v _=>hEach u v
  · change (∑ _u : V⊕Bool, ∑ _v : V⊕Bool,C)≤(Fintype.card (V⊕Bool):ℝ)^2*C
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    apply le_of_eq
    ring

end JSP960.BookPrivateCavity.SameM
