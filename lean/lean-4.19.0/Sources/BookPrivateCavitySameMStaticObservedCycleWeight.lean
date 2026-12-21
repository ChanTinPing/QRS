module

public import BookPrivateCavitySameMStaticObservedCycleCollision
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def simpleCycleTailRoster (N : V→Finset V) (k : ℕ) : Finset (List V) := by
  classical
  exact Finset.univ.biUnion (fun x=>
    (fixedStartHostWalk N (k-1) x).filter (fun w=>w.Nodup ∧ x∈N (w.getLastD x)))

theorem simpleCycleTailRoster_mem (N : V→Finset V) (k : ℕ) (w : List V) :
    w∈simpleCycleTailRoster N k ↔
      ∃ x,IsHostWalkFrom N (k-1) x w ∧ w.Nodup ∧ x∈N (w.getLastD x) := by
  unfold simpleCycleTailRoster
  simp [Finset.mem_biUnion,fixedStartHostWalk_spec]

omit [Fintype V] [DecidableEq V] in
theorem induced_walk_support_host (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,G.Adj x y→y∈N x) (S : Set V)
    {x y : S} (p : (G.induce S).Walk x y) :
    IsHostWalkFrom N p.length x.1 (p.support.map Subtype.val) := by
  induction p with
  | nil => exact .zero _
  | cons h q ih => exact .next (hAdj _ _ h) ih

omit [Fintype V] [DecidableEq V] in
theorem induced_walk_support_last (G : SimpleGraph V) (S : Set V)
    {x y : S} (p : (G.induce S).Walk x y) (z : V) :
    (p.support.map Subtype.val).getLastD z=y.1 := by
  induction p generalizing z with
  | nil => simp [List.getLastD_cons,List.getLastD_nil]
  | cons h q ih => rw [SimpleGraph.Walk.support_cons,List.map_cons,List.getLastD_cons,ih]

theorem simpleCycleTailRoster_of_induced_cycle (G : SimpleGraph V) (N : V→Finset V)
    (hAdj : ∀ x y,G.Adj x y→y∈N x) (S : Set V) {x : S}
    (p : (G.induce S).Walk x x) (hp : p.IsCycle) :
    ∃ w∈simpleCycleTailRoster N p.length,∀ z∈w,z∈S := by
  cases p with
  | nil => exact False.elim (hp.not_of_nil)
  | cons a q =>
    rename_i y
    let w := q.support.map Subtype.val
    have hw : IsHostWalkFrom N q.length y.1 w := induced_walk_support_host G N hAdj S q
    have hD : w.Nodup := by
      have h : q.support.Nodup := hp.support_nodup
      exact h.map Subtype.val_injective
    have hEnd : w.getLastD y.1=x.1 := induced_walk_support_last G S q _
    refine ⟨w,(simpleCycleTailRoster_mem _ _ _).mpr ⟨y.1,?_,hD,?_⟩,?_⟩
    · simpa using hw
    · rw [hEnd]
      exact hAdj _ _ a
    · intro z hz
      obtain ⟨c,_,hc⟩ := List.mem_map.mp hz
      exact hc ▸ c.2


def cycleFreezeEdges (w : List V) (x : V) : Finset (Sym2 V) :=
  insert (Sym2.mk (w.getLastD x,x)) (walkFreezeEdges w)

omit [Fintype V] in
theorem cycleFreezeEdges_card_le (N : V→Finset V) {k : ℕ} {x : V} {w : List V}
    (hw : IsHostWalkFrom N (k-1) x w) (hk : 0<k) :
    (cycleFreezeEdges w x).card≤k := by
  unfold cycleFreezeEdges
  exact (Finset.card_insert_le _ _).trans (by have := walkFreezeEdges_card_le N hw; omega)

noncomputable def frozenCycledRowCover (F : Finset (Sym2 V)) (uv : Bool) (d parity k : ℕ)
    (X : RowState V) : Finset (List V) := by
  classical
  exact (simpleCycleTailRoster (frozenNeighborhood F) k).filter (fun w=>
    ∃ c : Bool,X∈cappedPinnedRows F uv d parity (listAlternatingPins (k-1) (w,c)))

theorem trueRowCycle_visible_cover (A : V→V→Bool) (sym : ∀ x y,A x y=A y x)
    (X : RowState V) (b : Sym2 V→Bool) (uv : Bool) (d parity k : ℕ)
    (hk : 2≤k) {x : V} {w : List V}
    (hw : IsHostWalkFrom (rowXorNeighbors A X) (k-1) x w) (hD : w.Nodup)
    (hLast : x∈rowXorNeighbors A X (w.getLastD x))
    (hMask : ∀ e∈cycleFreezeEdges w x,b e=false)
    (hCap : X∈cappedRowStates (fullExposedEdges A sym b) uv d parity) :
    w∈frozenCycledRowCover (fullExposedEdges A sym b) uv d parity k X := by
  classical
  let F := fullExposedEdges A sym b
  have hL := hostWalk_length _ hw
  let P := numberedFromList w hL hD
  have hF : IsHostWalkFrom (frozenNeighborhood F) (k-1) x w :=
    retained_walk_frozen_of_sub A sym b (rowXorNeighbors A X)
      (fun t y h=>(mem_rowXorNeighbors A X t y).mp h |>.2.2) hw
      (fun e he=>hMask e (Finset.mem_insert_of_mem he))
  have hClose : x∈frozenNeighborhood F (w.getLastD x) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
    · exact (mem_rowXorNeighbors _ _ _ _).mp hLast |>.2.2
    · exact hMask _ (Finset.mem_insert_self _ _)
  have hSteps (i : Fin (k-1)) : numberedStep P i∈F := by
    have h := numberedFromList_adjacent (frozenNeighborhood F) hF hL hD i
    exact (Finset.mem_filter.mp h).2
  have hEx (i : Fin ((k-1)+1)) : rowExclusive X (P.tip i) := by
    by_cases h : i.val<k-1
    · let j : Fin (k-1) := ⟨i.val,h⟩
      have hi : j.castSucc=i := Fin.ext rfl
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hw hL hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.1
    · let j : Fin (k-1) := ⟨k-2,by omega⟩
      have hi : j.succ=i := by
        apply Fin.ext
        have hi := i.isLt
        change k-2+1=i.val
        omega
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hw hL hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.2.1
  obtain ⟨c,hp⟩ := actual_XOR_event_in_two_pin_fibres F uv d parity P X hCap hSteps hEx
  exact Finset.mem_filter.mpr ⟨(simpleCycleTailRoster_mem _ _ _).mpr ⟨x,hF,hD,hClose⟩,c,
    by simpa only [listAlternatingPins,dif_pos (And.intro hL hD),P] using hp⟩

theorem simpleCycleTailRoster_mono (N M : V→Finset V) (k : ℕ) (hle : ∀ x,N x⊆M x) :
    simpleCycleTailRoster N k⊆simpleCycleTailRoster M k := by
  intro w hw
  obtain ⟨x,hW,hD,hClose⟩ := (simpleCycleTailRoster_mem N k w).mp hw
  have ht {j : ℕ} {y : V} {t : List V} (h : IsHostWalkFrom N j y t) :
      IsHostWalkFrom M j y t := by
    induction h with
    | zero => exact .zero _
    | next hxy _ ih => exact .next (hle _ hxy) ih
  exact (simpleCycleTailRoster_mem M k w).mpr ⟨x,ht hW,hD,hle _ hClose⟩


theorem cappedCycleCover_row_weight_bound (A : V→V→Bool) (sym : ∀ x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r k : ℕ) (uv : Bool)
    (hk : 0<k) (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r) :
    let F := fullExposedEdges A sym b
    let M := exactOutsideFullBudget A sym b Base
    let R := fullMaskedEdges b
    let U := cappedRowStates F uv d parity
    let W := ∑ X∈U,rowWeight F R p uv M X
    (∑ X∈U,rowWeight F R p uv M X*((frozenCycledRowCover F uv d parity k X).card:ℝ))≤
      2*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^k*
        ((simpleCycleTailRoster (frozenNeighborhood F) k).card:ℝ)*W := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let M := exactOutsideFullBudget A sym b Base
  let R := fullMaskedEdges b
  let U := cappedRowStates F uv d parity
  let W := ∑ X∈U,rowWeight F R p uv M X
  let C := simpleCycleTailRoster (frozenNeighborhood F) k
  let J := C ×ˢ (Finset.univ : Finset Bool)
  let ok (X : RowState V) (s : List V×Bool) :=
    X∈cappedPinnedRows F uv d parity (listAlternatingPins (k-1) s)
  have hCover (X : RowState V) :
      frozenCycledRowCover F uv d parity k X=(J.filter (ok X)).image Prod.fst := by
    ext w
    unfold frozenCycledRowCover J C ok
    simp [Finset.mem_image,Finset.mem_product]
  have hCard (X : RowState V) :
      ((frozenCycledRowCover F uv d parity k X).card:ℝ)≤∑ s∈J,if ok X s then (1:ℝ) else 0 := by
    rw [hCover X,←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (Finset.card_image_le (s:=J.filter (ok X)) (f:=Prod.fst))
  change (∑ X∈U,rowWeight F R p uv M X*((frozenCycledRowCover F uv d parity k X).card:ℝ))≤
      2*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^k*(C.card:ℝ)*W
  have hW (X : RowState V) : 0≤rowWeight F R p uv M X := by unfold rowWeight; positivity
  refine (Finset.sum_le_sum (fun X _=>mul_le_mul_of_nonneg_left (hCard X) (hW X))).trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hEach (s : List V×Bool) (hs : s∈J) :
      (∑ X∈U,rowWeight F R p uv M X*(if ok X s then (1:ℝ) else 0))≤
        (200*Real.exp 4)*W*(pinActivityCap (Fintype.card V))^k := by
    have hh := (Finset.mem_product.mp hs).1
    have hW' := (simpleCycleTailRoster_mem _ _ _).mp hh
    have hPath : s∈rootedColoredPath (frozenNeighborhood F) (k-1) := by
      rcases s with ⟨w,c⟩
      obtain ⟨x,hx,hD,_⟩ := hW'
      exact (rootedColoredPath_spec _ _ _ _).mpr ⟨⟨x,hx⟩,hD⟩
    have hPin := (actual_static_positive_pins_final A sym b Base (listAlternatingPins (k-1) s)
      p d parity r uv hData hParity hZ hdLo hdHi hD hRoom hRoom').1
    have hl := rootedColoredPath_pins_card _ _ _ hPath
    rw [hl,show k-1+1=k by omega] at hPin
    refine le_trans (le_of_eq ?_) (hPin.trans_eq ?_)
    swap
    · change 200*Real.exp 4*(pinActivityCap (Fintype.card V))^k*W=_
      ring
    unfold cappedPinnedRows
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro X hx
    simp only [ok,cappedPinnedRows,Finset.mem_filter,U,hx,true_and]
    split <;> simp_all [F,R,M]
  refine (Finset.sum_le_sum hEach).trans_eq ?_
  simp only [Finset.sum_const,nsmul_eq_mul,J,Finset.card_product,Finset.card_univ,Fintype.card_bool,Nat.cast_mul]
  ring


/-- General pushforward through an actual visible certificate: any score of the
hidden two rows is summed with its literal number of fixed-edge/parity completions. -/
theorem staticObservationCertificate_row_score {k : ℕ} (hk : k<2) (d : ℕ)
    (key : StaticCappedKey V) (H : StaticObservationCertificate k d key) (w : RowState V→ℝ) :
    let F := fullExposedEdges H.A H.sym key.1
    let M := exactOutsideFullBudget H.A H.sym key.1 H.Base
    let uv := key.2.2.1
    let parity := actualGraphRowParity k uv
    (∑ x∈staticKeyFibre (k:=k) d key,w (decodedRootRows x.1.1))=
      ∑ X∈cappedRowStates F uv d parity,
        rowWeight F (fullMaskedEdges key.1) (actualGraphOutsideParity V k) uv M X*w X := by
  classical
  rcases key with ⟨b,m,uv,F,cap⟩
  have he : cap=true := H.cap
  subst cap
  dsimp only
  let M := m.val-(if uv then 1 else 0)
  let p := actualGraphOutsideParity V k
  let parity := actualGraphRowParity k uv
  have hp : parity<2 := Nat.mod_lt _ (by decide)
  have hF : fullExposedEdges H.A H.sym b=F := H.exterior
  have hM : exactOutsideFullBudget H.A H.sym b H.Base=M := H.budget
  have hB : 2*d≤M := hM ▸ H.budgetLower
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
  rw [staticCappedKey_fibre_sum hk d b m uv F H.bridgeFits (fun G=>w (decodedRootRows G))]
  change (∑ G∈physicalObservationGraphs F b p uv M d parity,w (decodedRootRows G))=
    ∑ X∈cappedRowStates (fullExposedEdges H.A H.sym b) uv d parity,
      rowWeight (fullExposedEdges H.A H.sym b) (fullMaskedEdges b) p uv
        (exactOutsideFullBudget H.A H.sym b H.Base) X*w X
  rw [physicalObservationGraphs_sum F b p uv M d parity hp hFF hFD w,hF,hM]
  exact cappedObservedCodes_row_sum F (fullMaskedEdges b) p uv M d parity hB w


noncomputable def staticObservedCycleScore (k d L : ℕ) (x : StaticParityGraphType V k × (Sym2 V→Bool)) : ℝ :=
  let t := staticCappedKey d x
  ((frozenCycledRowCover t.2.2.2.1 t.2.2.1 d (actualGraphRowParity k t.2.2.1) L (decodedRootRows x.1.1)).card:ℝ)

def StaticVisibleCycleCap (L : ℕ) (B : ℝ) (key : StaticCappedKey V) : Prop :=
  ((simpleCycleTailRoster (frozenNeighborhood key.2.2.2.1) L).card:ℝ)≤B

theorem staticObservationCertificate_cycle_score {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 0<L)
    (B : ℝ) (key : StaticCappedKey V) (H : StaticObservationCertificate k d key)
    (hB : StaticVisibleCycleCap L B key)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ x∈staticKeyFibre (k:=k) d key,staticObservedCycleScore k d L x)≤
      2*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L*B*((staticKeyFibre (k:=k) d key).card:ℝ) := by
  classical
  let uv := key.2.2.1
  let parity := actualGraphRowParity k uv
  let F := fullExposedEdges H.A H.sym key.1
  let w (X : RowState V) := ((frozenCycledRowCover F uv d parity L X).card:ℝ)
  have hs : (∑ x∈staticKeyFibre (k:=k) d key,staticObservedCycleScore k d L x)=
      ∑ x∈staticKeyFibre (k:=k) d key,w (decodedRootRows x.1.1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    unfold staticObservedCycleScore w
    rw [hx']
    dsimp only [F,uv,parity]
    rw [H.exterior]
  rw [hs,staticObservationCertificate_row_score hk d key H w]
  have hC := staticObservationCertificate_row_score hk d key H (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hC
  rw [hC]
  have h := cappedCycleCover_row_weight_bound H.A H.sym key.1 H.Base (actualGraphOutsideParity V k)
    d parity H.r L uv hL H.data H.parity hZ hdLo hdHi H.degree H.room H.roomLower
  dsimp only at h ⊢
  refine h.trans ?_
  have hz : 0≤pinActivityCap (Fintype.card V) := by unfold pinActivityCap; positivity
  have hh : ((simpleCycleTailRoster (frozenNeighborhood F) L).card:ℝ)≤B := by
    unfold F
    rw [H.exterior]
    exact hB
  have hh' := mul_le_mul_of_nonneg_left hh (show 0≤2*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L
    by positivity)
  exact mul_le_mul_of_nonneg_right hh' (Finset.sum_nonneg (fun X _=>by unfold rowWeight; positivity))

theorem staticActualCommonCycleScore {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 0<L) (B : ℝ) (hB : 0≤B)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (kept : StaticParityGraphType V k × (Sym2 V→Bool)→Bool)
    (hReady : ∀ x,kept x=true → Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) ∧
      StaticVisibleCycleCap L B (staticCappedKey d x))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ G, staticCommonMass P G *
      (∑ b,maskWeight q b*(if kept (G,b) then staticObservedCycleScore k d L (G,b) else 0)))≤
      2*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L*B := by
  classical
  let vis (key : StaticCappedKey V) := decide (Nonempty (StaticObservationCertificate k d key) ∧
    StaticVisibleCycleCap L B key)
  have hz : 0≤pinActivityCap (Fintype.card V) := by unfold pinActivityCap; positivity
  apply uniformMatchingSection_independent_mask staticGraphEdgeCount P
    (maskWeight q) hP hMass (maskWeight_nonneg q hq hq') (maskWeight_total q)
    (staticCappedKey d) (fun y=>y.2.1) Prod.fst (fun _ _=>rfl) (fun _ _=>rfl)
    kept vis (staticObservedCycleScore k d L) _
    (fun _=>Nat.cast_nonneg _) (by positivity)
  · intro key h
    have H : Nonempty (StaticObservationCertificate k d key) ∧ StaticVisibleCycleCap L B key :=
      of_decide_eq_true h
    exact staticObservationCertificate_cycle_score hk d L hL B key (Classical.choice H.1) H.2 hZ hdLo hdHi
  · intro x hx
    exact decide_eq_true (hReady x hx)


noncomputable def actualRootXorCycleRoster {k : ℕ} (L : ℕ) (G : StaticParityGraphType V k) : Finset (List V) :=
  simpleCycleTailRoster (rowXorNeighbors (parityGraphOutside G) (decodedRootRows G.1)) L

theorem actualRootXorCycleRoster_mask_average {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 2≤L)
    (G : StaticParityGraphType V k) (good : (Sym2 V→Bool)→Bool)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : (L:ℝ)*q+ε≤1/2)
    (hGood : weightedTest (maskWeight q) (fun b=> !good b)≤ε)
    (hCap : ∀ b,good b=true → (staticCappedKey d (G,b)).2.2.2.2=true) :
    ((actualRootXorCycleRoster L G).card:ℝ)≤
      2*∑ b,maskWeight q b*(if good b then staticObservedCycleScore k d L (G,b) else 0) := by
  classical
  let A := parityGraphOutside G
  let sym := parityGraphOutside_sym G
  let X := decodedRootRows G.1
  let uv := decodedRootBridge G.1
  let parity := actualGraphRowParity k uv
  let N := rowXorNeighbors A X
  let Z := actualRootXorCycleRoster L G
  let cover (b : Sym2 V→Bool) :=
    if good b then frozenCycledRowCover (fullExposedEdges A sym b) uv d parity L X else ∅
  have hWitness (w : List V) (hw : w∈Z) :=
    (simpleCycleTailRoster_mem N L w).mp hw
  let edges (w : List V) := if h : w∈Z then cycleFreezeEdges w (Classical.choose (hWitness w h)) else ∅
  have hSpec (w : List V) (hw : w∈Z) :
      (edges w).card≤L ∧ ∀ b,good b=true → (∀ e∈edges w,b e=false)→w∈cover b := by
    dsimp only [edges]
    rw [dif_pos hw]
    obtain ⟨ha,hD,hLast⟩ := Classical.choose_spec (hWitness w hw)
    refine ⟨cycleFreezeEdges_card_le N ha (by omega),?_⟩
    intro b hg hMask
    have hCap' := staticCappedKey_cappedRows hk d G b (hCap b hg)
    have h := trueRowCycle_visible_cover A sym X b uv d parity L hL ha hD hLast hMask hCap'
    simpa [cover,hg] using h
  have h := retained_roster_card_expectation (G:=Unit) (fun _=>1) (fun _=>zero_le_one)
    (fun _=>Z) (fun _=>cover) (fun _=>good) q ε hq hq' (fun _=>hGood) (fun _=>edges)
    (fun _ w hw=> (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (hSpec w hw).1) hq) _).trans hSmall)
    (fun _ w hw b hg hm=>(hSpec w hw).2 b hg hm)
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at h
  refine h.trans_eq ?_
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  cases hb : good b <;> simp [cover,hb,staticObservedCycleScore,staticCappedKey,A,sym,X,uv,parity,parityGraphObsExterior]
  exact Or.inl rfl

theorem staticVisibleCycleCap_of_host {k : ℕ} (d L : ℕ) (B : ℝ) (G : StaticParityGraphType V k)
    (b : Sym2 V→Bool)
    (hB : ((simpleCycleTailRoster (fullNeighbors (parityGraphOutside G)) L).card:ℝ)≤B) :
    StaticVisibleCycleCap L B (staticCappedKey d (G,b)) := by
  refine le_trans ?_ hB
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  refine simpleCycleTailRoster_mono _ _ L (fun x t ht=>?_ )
  have hE : Sym2.mk (x,t)∈fullExposedEdges (parityGraphOutside G) (parityGraphOutside_sym G) b :=
    (Finset.mem_filter.mp ht).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hE).2.1⟩

theorem actualCommon_root_cycle_count {k : ℕ} (hk : k<2) (d L : ℕ) (hL : 2≤L)
    (B : ℝ) (hB : 0≤B)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (goodMask : StaticParityGraphType V k→(Sym2 V→Bool)→Bool)
    (hReady : ∀ G b,keptGraph G=true → goodMask G b=true →
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))))
    (hShort : ∀ G,keptGraph G=true → ((simpleCycleTailRoster (fullNeighbors (parityGraphOutside G)) L).card:ℝ)≤B)
    (hSmall : (L:ℝ)*q+ε≤1/2)
    (hGood : ∀ G,keptGraph G=true → weightedTest (maskWeight q) (fun b=> !goodMask G b)≤ε)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ G, if keptGraph G then staticCommonMass P G*((actualRootXorCycleRoster L G).card:ℝ) else 0)≤
      4*(200*Real.exp 4)*(pinActivityCap (Fintype.card V))^L*B := by
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && goodMask x.1 x.2
  have hC (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) ∧
        StaticVisibleCycleCap L B (staticCappedKey d x) := by
    have hh := Bool.and_eq_true_iff.mp hx
    exact ⟨hReady x.1 x.2 hh.1 hh.2,staticVisibleCycleCap_of_host d L B x.1 x.2 (hShort x.1 hh.1)⟩
  have hAll := staticActualCommonCycleScore hk d L (by omega) B hB P hP hMass q hq hq' kept hC hZ hdLo hdHi
  have h := mul_le_mul_of_nonneg_left hAll (show (0:ℝ)≤2 by norm_num)
  refine le_trans ?_ (h.trans_eq (by ring))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro G _
  have hW : 0≤staticCommonMass P G :=
    le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  cases hG : keptGraph G
  · simp [hG,kept]
  · have hCap (b : Sym2 V→Bool) (hb : goodMask G b=true) :
        (staticCappedKey d (G,b)).2.2.2.2=true :=
      (Classical.choice (hReady G b hG hb)).cap
    have hR := actualRootXorCycleRoster_mask_average hk d L hL G (goodMask G)
      q ε hq hq' hSmall (hGood G hG) hCap
    simp only [hG,if_true,kept,Bool.true_and]
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR.trans_eq (mul_comm _ _)) hW

end JSP960.BookPrivateCavity.SameM
