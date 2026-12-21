module

public import BookPrivateCavitySameMStaticObservedRelabel
public import BookPrivateCavitySameMStaticListPins
public import BookPrivateCavitySameMStaticPathColour
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem hostWalk_adjacent_get (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (i : ℕ) (hi : i+1<w.length) :
    w[i+1]'hi∈N (w[i]'(by omega)) := by
  induction h generalizing i with
  | zero x => simp at hi
  | @next k x y w hxy hw ih =>
    cases i with
    | zero =>
      cases hw <;> exact hxy
    | succ i =>
      exact ih i (by simpa using hi)

omit [Fintype V] [DecidableEq V] in
theorem numberedFromList_adjacent (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (h : IsHostWalkFrom N k x w) (hL : w.length=k+1) (hD : w.Nodup) (i : Fin k) :
    (numberedFromList w hL hD).tip i.succ∈N ((numberedFromList w hL hD).tip i.castSucc) := by
  exact hostWalk_adjacent_get N h i.val (by have := i.isLt; omega)

theorem actual_XOR_path_visible_witness (A : V→V→Bool) (sym : ∀ x y,A x y=A y x)
    (X : RowState V) (b : Sym2 V→Bool) (uv : Bool) (d parity : ℕ)
    {k : ℕ} (hk : 0<k) {x : V} {w : List V}
    (hW : IsHostWalkFrom (rowXorNeighbors A X) k x w) (hD : w.Nodup)
    (hMask : ∀ e∈walkFreezeEdges w,b e=false)
    (hCap : X∈cappedRowStates (fullExposedEdges A sym b) uv d parity) :
    ∃ s∈rootedColoredPath (frozenNeighborhood (fullExposedEdges A sym b)) k,
      X∈cappedPinnedRows (fullExposedEdges A sym b) uv d parity (listAlternatingPins k s) := by
  classical
  let F := fullExposedEdges A sym b
  have hL := hostWalk_length (rowXorNeighbors A X) hW
  let P : NumberedTipPath V k := numberedFromList w hL hD
  have hF : IsHostWalkFrom (frozenNeighborhood F) k x w :=
    retained_walk_frozen_of_sub A sym b (rowXorNeighbors A X)
      (fun t y h=>(mem_rowXorNeighbors A X t y).mp h |>.2.2) hW hMask
  have hSteps (i : Fin k) : numberedStep P i∈F := by
    have h := numberedFromList_adjacent (frozenNeighborhood F) hF hL hD i
    exact (Finset.mem_filter.mp h).2
  have hEx (i : Fin (k+1)) : rowExclusive X (P.tip i) := by
    by_cases h : i.val<k
    · let j : Fin k := ⟨i.val,h⟩
      have hi : j.castSucc=i := Fin.ext rfl
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hW hL hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.1
    · let j : Fin k := ⟨k-1,by omega⟩
      have hi : j.succ=i := by
        apply Fin.ext
        have hi := i.isLt
        change k-1+1=i.val
        omega
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hW hL hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.2.1
  obtain ⟨c,hp⟩ := actual_XOR_event_in_two_pin_fibres F uv d parity P X hCap hSteps hEx
  refine ⟨(w,c),(rootedColoredPath_spec _ k w c).mpr ⟨⟨x,hF⟩,hD⟩,?_⟩
  simpa only [listAlternatingPins,dif_pos (And.intro hL hD),P] using hp


noncomputable def frozenLongRowScore (F : Finset (Sym2 V)) (uv : Bool) (d parity k : ℕ)
    (X : RowState V) : ℝ :=
  (((rootedColoredPath (frozenNeighborhood F) k).filter
    (fun s=>X∈cappedPinnedRows F uv d parity (listAlternatingPins k s))).card:ℝ)

theorem frozenLongRowScore_one_of_witness (F : Finset (Sym2 V)) (uv : Bool) (d parity k : ℕ) (X : RowState V)
    (h : ∃ s∈rootedColoredPath (frozenNeighborhood F) k,
      X∈cappedPinnedRows F uv d parity (listAlternatingPins k s)) :
    1≤frozenLongRowScore F uv d parity k X := by
  unfold frozenLongRowScore
  obtain ⟨s,hs,hp⟩ := h
  exact_mod_cast Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨hs,hp⟩⟩

theorem frozenLongRowScore_weighted_sum (F R : Finset (Sym2 V)) (p : Finset V)
    (uv : Bool) (M d parity k : ℕ) :
    (∑ X∈cappedRowStates F uv d parity, rowWeight F R p uv M X * frozenLongRowScore F uv d parity k X) =
      ∑ s∈rootedColoredPath (frozenNeighborhood F) k,
        ∑ X∈cappedPinnedRows F uv d parity (listAlternatingPins k s),rowWeight F R p uv M X := by
  classical
  have hSum (X : RowState V) : frozenLongRowScore F uv d parity k X=
      ∑ s∈rootedColoredPath (frozenNeighborhood F) k,
       if X∈cappedPinnedRows F uv d parity (listAlternatingPins k s) then 1 else 0 := by
    unfold frozenLongRowScore
    rw [←Finset.sum_filter]
    simp
  simp_rw [hSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  unfold cappedPinnedRows
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro X hX
  simp only [Finset.mem_filter,hX,true_and]
  split <;> simp_all

theorem observed_code_longPathBudget (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (hBudget : 2*d≤exactOutsideFullBudget A sym b Base) (k : ℕ) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let M := exactOutsideFullBudget A sym b Base
    let U := cappedObservedCodes F R p uv M d parity
    (∑ z∈U,frozenLongRowScore F uv d parity k z.1) ≤
      2*(200*Real.exp 4)*(Fintype.card V:ℝ)*pinActivityCap (Fintype.card V)*(117/125:ℝ)^k*(U.card:ℝ) := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let M := exactOutsideFullBudget A sym b Base
  let U := cappedObservedCodes F R p uv M d parity
  change (∑ z∈U,frozenLongRowScore F uv d parity k z.1)≤
     2*(200*Real.exp 4)*(Fintype.card V:ℝ)*pinActivityCap (Fintype.card V)*(117/125:ℝ)^k*(U.card:ℝ)
  unfold U
  rw [cappedObservedCodes_row_sum F R p uv M d parity hBudget (frozenLongRowScore F uv d parity k),
    frozenLongRowScore_weighted_sum]
  have hU := cappedObservedCodes_row_sum F R p uv M d parity hBudget (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hU
  rw [hU]
  exact (actual_alternating_path_mass_sum A sym b Base p d parity r uv hData hParity hZ hdLo hdHi
    hD hRoom hRoom' k).trans_eq (by ring)


noncomputable def observedLongPathBound (V : Type*) [Fintype V] (k : ℕ) : ℝ :=
  2*(200*Real.exp 4)*(Fintype.card V:ℝ)*pinActivityCap (Fintype.card V)*(117/125:ℝ)^k

omit [DecidableEq V] in
theorem observedLongPathBound_nonneg (k : ℕ) : 0≤observedLongPathBound V k := by
  unfold observedLongPathBound pinActivityCap
  positivity

noncomputable def staticObservedLongScore (k d L : ℕ) (x : StaticParityGraphType V k × (Sym2 V→Bool)) : ℝ :=
  let t := staticCappedKey d x
  frozenLongRowScore t.2.2.2.1 t.2.2.1 d (actualGraphRowParity k t.2.2.1) L (decodedRootRows x.1.1)

theorem staticObservationCertificate_longPath {k : ℕ} (hk : k<2) (d L : ℕ)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (key : StaticCappedKey V) (H : StaticObservationCertificate k d key) :
    (∑ x∈staticKeyFibre (k:=k) d key,staticObservedLongScore k d L x)≤
      observedLongPathBound V L*((staticKeyFibre (k:=k) d key).card:ℝ) := by
  classical
  rcases key with ⟨b,m,uv,F,cap⟩
  have he : cap=true := H.cap
  subst cap
  let M := m.val-(if uv then 1 else 0)
  let p := actualGraphOutsideParity V k
  let parity := actualGraphRowParity k uv
  have hp : parity<2 := Nat.mod_lt _ (by decide)
  let w := frozenLongRowScore F uv d parity L
  have hF : fullExposedEdges H.A H.sym b=F := H.exterior
  have hM : exactOutsideFullBudget H.A H.sym b H.Base=M := H.budget
  have hFF : ∀ e∈F,b e=false := by
    rw [←hF]
    intro e he
    exact (Finset.mem_filter.mp he).2.2
  have hFD : ∀ e∈F,¬e.IsDiag := by
    rw [←hF]
    intro e
    refine Sym2.inductionOn e ?_
    intro x y he hDiag
    have hxy := Sym2.mk_isDiag_iff.mp hDiag
    subst y
    have hxx : H.A x x=true := (Finset.mem_filter.mp he).2.1
    exact H.data.triangle x x x hxx hxx hxx
  have hr : (∑ x∈staticKeyFibre (k:=k) d (b,m,uv,F,true),staticObservedLongScore k d L x)=
      ∑ x∈staticKeyFibre (k:=k) d (b,m,uv,F,true),w (decodedRootRows x.1.1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : staticCappedKey d x=(b,m,uv,F,true) := (Finset.mem_filter.mp hx).2
    unfold staticObservedLongScore w
    rw [hx']
  rw [hr,staticCappedKey_fibre_sum hk d b m uv F H.bridgeFits (fun G=>w (decodedRootRows G))]
  have hc := staticCappedKey_fibre_sum hk d b m uv F H.bridgeFits (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  rw [hc]
  rw [physicalObservationGraphs_sum F b p uv M d parity hp hFF hFD w]
  have hc' := physicalObservationGraphs_sum F b p uv M d parity hp hFF hFD (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hc'
  rw [hc']
  have hh := observed_code_longPathBudget H.A H.sym b H.Base p d parity H.r uv
    H.data H.parity hZ hdLo hdHi H.degree H.room H.roomLower H.budgetLower L
  dsimp only at hh
  rw [hF,hM] at hh
  exact hh


theorem staticActualCommonLongScore {k : ℕ} (hk : k<2) (d L : ℕ)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (kept : StaticParityGraphType V k × (Sym2 V→Bool)→Bool)
    (hReady : ∀ x,kept x=true → Nonempty (StaticObservationCertificate k d (staticCappedKey d x)))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ G, staticCommonMass P G *
      (∑ b,maskWeight q b*(if kept (G,b) then staticObservedLongScore k d L (G,b) else 0)))≤
      observedLongPathBound V L := by
  classical
  let vis (key : StaticCappedKey V) := decide (Nonempty (StaticObservationCertificate k d key))
  apply uniformMatchingSection_independent_mask staticGraphEdgeCount P
    (maskWeight q) hP hMass (maskWeight_nonneg q hq hq') (maskWeight_total q)
    (staticCappedKey d) (fun y=>y.2.1) Prod.fst (fun _ _=>rfl) (fun _ _=>rfl)
    kept vis (staticObservedLongScore k d L) (observedLongPathBound V L)
    (fun _=>Nat.cast_nonneg _) (observedLongPathBound_nonneg L)
  · intro key h
    have H : Nonempty (StaticObservationCertificate k d key) := of_decide_eq_true h
    exact staticObservationCertificate_longPath hk d L hZ hdLo hdHi key (Classical.choice H)
  · intro x hx
    exact decide_eq_true (hReady x hx)

noncomputable def actualRootLongPath {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Bool := by
  classical
  exact decide (∃ x w,IsHostWalkFrom (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1))
    L x w ∧ w.Nodup)

theorem actualRootLongPath_mask_at_least_half {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 0<L)
    (G : StaticParityGraphType V k) (hg : actualRootLongPath L G=true)
    (good : (Sym2 V→Bool)→Bool) (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (hSmall : (L:ℝ)*q+ε≤1/2)
    (hGood : weightedTest (maskWeight q) (fun b=> !good b)≤ε)
    (hCap : ∀ b,good b=true → (staticCappedKey d (G,b)).2.2.2.2=true) :
    (1/2:ℝ)≤∑ b,maskWeight q b*(if good b then staticObservedLongScore k d L (G,b) else 0) := by
  classical
  obtain ⟨x,w,hW,hD⟩ := of_decide_eq_true hg
  let E := walkFreezeEdges w
  have hCard : E.card≤L := walkFreezeEdges_card_le _ hW
  have hKeep := finite_unmask_probability (maskWeight q) (maskWeight_nonneg q hq hq')
    (maskWeight_total q) E (fun e m=>m e) good q ε
    (fun p _=>(exact_mask_site_weight q p).le) hGood
  have hH : (1/2:ℝ)≤1-(E.card:ℝ)*q-ε := by
    have h := mul_le_mul_of_nonneg_right (show (E.card:ℝ)≤L by exact_mod_cast hCard) hq
    linarith only [h,hSmall]
  refine (hH.trans hKeep).trans ?_
  unfold weightedTest
  apply Finset.sum_le_sum
  intro b _
  by_cases hgb : good b=true
  · by_cases hBad : ∃ e∈E,b e=true
    · simp only [hgb,decide_true,Bool.not_true,Bool.true_and,Bool.false_eq_true,if_false,if_true]
      simp [hBad]
      exact mul_nonneg (maskWeight_nonneg q hq hq' b) (Nat.cast_nonneg _)
    · have hE (e) (he : e∈E) : b e=false := by
        by_contra hne
        exact hBad ⟨e,he,Bool.eq_true_of_not_eq_false hne⟩
      have hX := staticCappedKey_cappedRows hk d G b (hCap b hgb)
      have hWitness := actual_XOR_path_visible_witness (parityGraphOutside G) (parityGraphOutside_sym G)
        (decodedRootRows G.1) b (decodedRootBridge G.1) d (actualGraphRowParity k (decodedRootBridge G.1))
        hL hW hD hE hX
      have hs : 1≤staticObservedLongScore k d L (G,b) :=
        frozenLongRowScore_one_of_witness _ _ _ _ _ _ hWitness
      simp [hgb,hBad]
      exact (mul_one (maskWeight q b)).symm.le.trans (mul_le_mul_of_nonneg_left hs (maskWeight_nonneg q hq hq' b))
  · have hg' : good b=false := Bool.eq_false_of_not_eq_true hgb
    simp [hg']


theorem actualStaticHost_bad_long_path {k : ℕ} (hk : k<2) (d r L : ℕ)
    (hL : 0<L) (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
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
    (hSmall : (L:ℝ)*fixedMaskQ (Fintype.card V) +
      staticSharpMaskEnvelope (Fintype.card V)≤1/2) :
    weightedTest (staticCommonMass P) (fun G=>keptGraph G && actualRootLongPath L G)≤
      2*observedLongPathBound V L := by
  classical
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  let ε := staticSharpMaskEnvelope n
  have hn : 1≤n := by change (1:ℝ)≤(Fintype.card V:ℝ); exact_mod_cast (show 1≤Fintype.card V by omega)
  have hq : 0≤q := Real.rpow_nonneg (by linarith) _
  have hq' : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && actualStaticGoodMask x.1 x.2
  have hReady (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) := by
    have hh := Bool.and_eq_true_iff.mp hx
    exact staticActualHostRegime_certificate d r x.1 x.2 (hHost x.1 hh.1)
      (of_decide_eq_true hh.2) hCrops
  have hAll := staticActualCommonLongScore hk d L P hP hMass q hq hq' kept hReady hZ hdLo hdHi
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hAll (by norm_num))
  unfold weightedTest
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun G _=>?_ )
  have hW : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hSum0 : 0≤∑ b,maskWeight q b*(if kept (G,b) then staticObservedLongScore k d L (G,b) else 0) := by
    refine Finset.sum_nonneg (fun b _=>mul_nonneg (maskWeight_nonneg q hq hq' b) ?_)
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  by_cases hKeep : keptGraph G=true
  · by_cases hPath : actualRootLongPath L G=true
    · have hb := actualRootLongPath_mask_at_least_half hk d L hL G hPath
        (actualStaticGoodMask G) q ε hq hq' hSmall
        (actualStaticGoodMask_bad d r G (hHost G hKeep) hd hdHi hN hSharp)
        (fun b hg=>(Classical.choice (hReady (G,b) (Bool.and_eq_true_iff.mpr ⟨hKeep,hg⟩))).cap)
      simp only [hKeep,hPath,Bool.and_self,if_true]
      have hb' := mul_le_mul_of_nonneg_left hb hW
      simp only [kept,hKeep,Bool.true_and]
      linarith only [hb']
    · have h : actualRootLongPath L G=false := Bool.eq_false_of_not_eq_true hPath
      simp only [h,hKeep,Bool.true_and,Bool.false_eq_true,if_false]
      exact mul_nonneg (by norm_num) (mul_nonneg hW hSum0)
  · have h : keptGraph G=false := Bool.eq_false_of_not_eq_true hKeep
    simp only [h,Bool.false_and,Bool.false_eq_true,if_false]
    exact mul_nonneg (by norm_num) (mul_nonneg hW hSum0)

end JSP960.BookPrivateCavity.SameM
