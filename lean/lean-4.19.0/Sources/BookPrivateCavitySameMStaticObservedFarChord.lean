module

public import BookPrivateCavitySameMStaticObservedShortCollision
public import BookPrivateCavitySameMStaticPathTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actualRowXorWalk_exact_pins (A : V→V→Bool) (sym : ∀ x y,A x y=A y x)
    (X : RowState V) (b : Sym2 V→Bool) (uv : Bool) (d parity : ℕ)
    {L : ℕ} (hL : 0<L) {x : V} {w : List V}
    (hw : IsHostWalkFrom (rowXorNeighbors A X) L x w) (hD : w.Nodup)
    (hMask : ∀ e∈walkFreezeEdges w,b e=false)
    (hCap : X∈cappedRowStates (fullExposedEdges A sym b) uv d parity) :
    let F := fullExposedEdges A sym b
    IsHostWalkFrom (frozenNeighborhood F) L x w ∧
      ∃ c : Bool,X∈cappedPinnedRows F uv d parity (listAlternatingPins L (w,c)) := by
  classical
  let F := fullExposedEdges A sym b
  have hLen := hostWalk_length _ hw
  let P := numberedFromList w hLen hD
  have hF := retained_walk_frozen_of_sub A sym b (rowXorNeighbors A X)
      (fun t y h=>(mem_rowXorNeighbors A X t y).mp h |>.2.2) hw hMask
  have hSteps (i : Fin L) : numberedStep P i∈F :=
    (Finset.mem_filter.mp (numberedFromList_adjacent (frozenNeighborhood F) hF hLen hD i)).2
  have hEx (i : Fin (L+1)) : rowExclusive X (P.tip i) := by
    by_cases h : i.val<L
    · let j : Fin L := ⟨i.val,h⟩
      have hi : j.castSucc=i := Fin.ext rfl
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hw hLen hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.1
    · let j : Fin L := ⟨L-1,by omega⟩
      have hi : j.succ=i := by
        apply Fin.ext
        have hi := i.isLt
        change L-1+1=i.val
        omega
      have hW' := numberedFromList_adjacent (rowXorNeighbors A X) hw hLen hD j
      have h' := (mem_rowXorNeighbors A X (P.tip j.castSucc) (P.tip j.succ)).mp hW'
      rw [←hi]
      exact h'.2.1
  obtain ⟨c,hp⟩ := actual_XOR_event_in_two_pin_fibres F uv d parity P X hCap hSteps hEx
  exact ⟨hF,c,by simpa only [listAlternatingPins,dite_eq_left (And.intro hLen hD),P] using hp⟩

def actualWalkChordFreezeEdges (w : List V) (x z : V) : Finset (Sym2 V) :=
  insert (Sym2.mk (w.getLastD x) z) (insert (Sym2.mk z x) (walkFreezeEdges w))

omit [Fintype V] in
theorem actualWalkChordFreezeEdges_card_le (N : V→Finset V) {L : ℕ} {x z : V} {w : List V}
    (hw : IsHostWalkFrom N L x w) :
    (actualWalkChordFreezeEdges w x z).card≤L+2 := by
  unfold actualWalkChordFreezeEdges
  have h := (Finset.card_insert_le (Sym2.mk (w.getLastD x) z)
    (insert (Sym2.mk z x) (walkFreezeEdges w)))
  have h' := Finset.card_insert_le (Sym2.mk z x) (walkFreezeEdges w)
  have h'' := walkFreezeEdges_card_le N hw
  omega

noncomputable def rowActualChordAt (A : V→V→Bool) (X : RowState V)
    (L : ℕ) (x : V) : Finset (List V×V) :=
  ((fixedStartHostWalk (rowXorNeighbors A X) L x)×ˢ(Finset.univ : Finset V)).filter
    (fun p=>p.1.Nodup ∧ A (p.1.getLastD x) p.2=true ∧ A p.2 x=true)

noncomputable def frozenRowChordAt (F : Finset (Sym2 V)) (uv : Bool) (d parity L : ℕ)
    (X : RowState V) (x : V) : Finset (List V×V) := by
  classical
  exact (closedChordWitness (frozenNeighborhood F) L x).filter (fun p=>p.1.Nodup ∧
    ∃ c : Bool,X∈cappedPinnedRows F uv d parity (listAlternatingPins L (p.1,c)))

theorem actualRowChord_visible_of_mask (A : V→V→Bool) (sym : ∀ x y,A x y=A y x)
    (X : RowState V) (b : Sym2 V→Bool) (uv : Bool) (d parity L : ℕ)
    (hL : 0<L) (x : V) (w : List V) (z : V)
    (hw : (w,z)∈rowActualChordAt A X L x)
    (hMask : ∀ e∈actualWalkChordFreezeEdges w x z,b e=false)
    (hCap : X∈cappedRowStates (fullExposedEdges A sym b) uv d parity) :
    (w,z)∈frozenRowChordAt (fullExposedEdges A sym b) uv d parity L X x := by
  classical
  let F := fullExposedEdges A sym b
  obtain ⟨hRoster,hD,hY,hX⟩ := Finset.mem_filter.mp hw
  have hW := (fixedStartHostWalk_spec _ _ _ _).mp (Finset.mem_product.mp hRoster).1
  have hM (e) (he : e∈walkFreezeEdges w) : b e=false := hMask e
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
  obtain ⟨hF,hAlt⟩ := actualRowXorWalk_exact_pins A sym X b uv d parity hL hW hD hM hCap
  refine Finset.mem_filter.mpr ⟨?_,hD,hAlt⟩
  unfold closedChordWitness
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(fixedStartHostWalk_spec _ _ _ _).mpr hF,
    Finset.mem_univ _⟩,w.getLastD x,?_,?_,?_⟩
  · exact hostWalk_getLastD_is_last _ hW x
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hY,
      hMask _ (Finset.mem_insert_self _ _)⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hX,
      hMask _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩⟩


noncomputable def frozenRowColoredChordAt (F : Finset (Sym2 V)) (uv : Bool) (d parity L : ℕ)
    (X : RowState V) (x : V) (c : Bool) : Finset (List V×V) := by
  classical
  exact (closedChordWitness (frozenNeighborhood F) L x).filter (fun p=>p.1.Nodup ∧
    X∈cappedPinnedRows F uv d parity (listAlternatingPins L (p.1,c)))

theorem frozenRowChordAt_card_le_colored (F : Finset (Sym2 V)) (uv : Bool) (d parity L : ℕ)
    (X : RowState V) (x : V) :
    (frozenRowChordAt F uv d parity L X x).card≤
      ∑ c,(frozenRowColoredChordAt F uv d parity L X x c).card := by
  classical
  have h : frozenRowChordAt F uv d parity L X x⊆Finset.univ.biUnion
      (fun c=>frozenRowColoredChordAt F uv d parity L X x c) := by
    intro p hp
    obtain ⟨hP,hD,c,hC⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hP,hD,hC⟩⟩
  exact (Finset.card_le_card h).trans Finset.card_biUnion_le

theorem weighted_card_filter_transpose {X W : Type*} (prod : X→W→Prop) [DecidableRel prod]
    (U : Finset X) (S : Finset W) (f : X→ℝ) :
    (∑ X∈U,f X*((S.filter (prod X)).card:ℝ))=
      ∑ t∈S,∑ X∈U.filter (fun X=>prod X t),f X := by
  have h (x : X) : ((S.filter (prod x)).card:ℝ)=
      ∑ t∈S,(if prod x t then 1 else 0 : ℝ) := by rw [←Finset.sum_filter]; simp
  simp_rw [h,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl (fun x _=>by split <;> simp_all)

noncomputable def frozenColouredChordTail (F : Finset (Sym2 V)) (uv : Bool) (d parity L K : ℕ)
    (X : RowState V) : ℝ :=
  ∑ c : Bool,∑ j∈Finset.Ico L K,∑ x,((frozenRowColoredChordAt F uv d parity j X x c).card:ℝ)

theorem actual_row_weighted_chord_tail (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base : RowState V) (p : Finset V) (d parity r : ℕ) (uv : Bool)
    (hData : StaticExteriorInput A sym b Base p d)
    (hParity : ∀ S T : RowState V,rowPairEligible d S T→actualCropParityBounds A sym b Base S T p)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V))
    (hD : ∀x,degreeReal A x≤d)
    (hRoom : r+1+d*d+3*d≤Fintype.card V) (hRoom' : (1/5:ℝ)*(d:ℝ)^2≤r)
    (L K : ℕ) (T : ℝ) (hT : 0≤T)
    (hTrace : ∀ k∈Finset.Ico L K, ((Matrix.trace (frozenAdjMatrix
      (frozenNeighborhood (fullExposedEdges A sym b)) ^ (k+2)) : ℕ) : ℝ)≤T*(d:ℝ)^(k+2)) :
    let F := fullExposedEdges A sym b
    let R := fullMaskedEdges b
    let z := pinActivityCap (Fintype.card V)
    let M := exactOutsideFullBudget A sym b Base
    let U := cappedRowStates F uv d parity
    let W := ∑ X∈U,rowWeight F R p uv M X
    (∑ X∈U,rowWeight F R p uv M X*frozenColouredChordTail F uv d parity L K X)≤
      2*((200*Real.exp 4)*W)*T*(d:ℝ)^2*z*((117/125:ℝ)^L/(1-117/125)) := by
  classical
  dsimp only
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let z := pinActivityCap (Fintype.card V)
  let M := exactOutsideFullBudget A sym b Base
  let U := cappedRowStates F uv d parity
  let W := ∑ X∈U,rowWeight F R p uv M X
  let B := ((200*Real.exp 4)*W)*T*(d:ℝ)^2*z*((117/125:ℝ)^L/(1-117/125))
  change (∑ X∈U,rowWeight F R p uv M X*frozenColouredChordTail F uv d parity L K X)≤_
  unfold frozenColouredChordTail
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine le_trans (b:=∑ _c : Bool,B) (Finset.sum_le_sum fun c _=>?_) ?_
  · rw [Finset.sum_comm (s:=U) (t:=Finset.Ico L K)]
    simp_rw [Finset.sum_comm (s:=U) (t:=(Finset.univ : Finset V))]
    have hEq (j : ℕ) (x : V) :
        (∑ X∈U,rowWeight F R p uv M X*((frozenRowColoredChordAt F uv d parity j X x c).card:ℝ))=
        ∑ q∈closedChordWitness (frozenNeighborhood F) j x,if q.1.Nodup then
          ∑ X∈cappedPinnedRows F uv d parity (listAlternatingPins j (q.1,c)),rowWeight F R p uv M X else 0 := by
      unfold frozenRowColoredChordAt
      rw [weighted_card_filter_transpose]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hQ : q.1.Nodup
      · simp only [hQ,true_and,ite_true]
        congr 1
        ext X
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun h=>⟨(Finset.mem_filter.mp h).1,h⟩⟩
      · simp [hQ]
    simp_rw [hEq]
    exact actual_chord_mass_tail A sym b Base p d parity r uv hData hParity hZ hdLo hdHi hD
      hRoom hRoom' L K c T hT hTrace
  · simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_bool]
    change 2*B≤2*((200*Real.exp 4)*W)*T*(d:ℝ)^2*z*((117/125:ℝ)^L/(1-117/125))
    apply le_of_eq
    unfold B
    ring


noncomputable def staticObservedChordTailScore (k d L K : ℕ)
    (x : StaticParityGraphType V k × (Sym2 V→Bool)) : ℝ :=
  let t := staticCappedKey d x
  frozenColouredChordTail t.2.2.2.1 t.2.2.1 d (actualGraphRowParity k t.2.2.1) L K (decodedRootRows x.1.1)

def StaticVisibleChordTrace (d L K : ℕ) (T : ℝ) (key : StaticCappedKey V) : Prop :=
  ∀ j∈Finset.Ico L K, ((Matrix.trace (frozenAdjMatrix
    (frozenNeighborhood key.2.2.2.1)^(j+2)) : ℕ):ℝ)≤T*(d:ℝ)^(j+2)

noncomputable def staticChordTailBound (n : ℝ) (d L : ℕ) (T : ℝ) : ℝ :=
  2*(200*Real.exp 4)*T*(d:ℝ)^2*pinActivityCap n*((117/125:ℝ)^L/(1-117/125))

theorem staticChordTailBound_nonneg (n : ℝ) (d L : ℕ) (T : ℝ) (hT : 0≤T) :
    0≤staticChordTailBound n d L T := by
  unfold staticChordTailBound pinActivityCap
  positivity

theorem staticObservationCertificate_chordTail {k : ℕ} (hk : k<2) (d L K : ℕ) (T : ℝ) (hT : 0≤T)
    (key : StaticCappedKey V) (H : StaticObservationCertificate k d key)
    (hTrace : StaticVisibleChordTrace d L K T key)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ x∈staticKeyFibre (k:=k) d key,staticObservedChordTailScore k d L K x)≤
      staticChordTailBound (Fintype.card V) d L T*((staticKeyFibre (k:=k) d key).card:ℝ) := by
  classical
  let uv := key.2.2.1
  let parity := actualGraphRowParity k uv
  let F := fullExposedEdges H.A H.sym key.1
  let w := frozenColouredChordTail F uv d parity L K
  have hs : (∑ x∈staticKeyFibre (k:=k) d key,staticObservedChordTailScore k d L K x)=
      ∑ x∈staticKeyFibre (k:=k) d key,w (decodedRootRows x.1.1) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    unfold staticObservedChordTailScore w
    rw [hx']
    dsimp only [F,uv,parity]
    rw [H.exterior]
  rw [hs,staticObservationCertificate_row_score hk d key H w]
  have hC := staticObservationCertificate_row_score hk d key H (fun _=>1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hC
  rw [hC]
  have hh : ∀ j∈Finset.Ico L K,((Matrix.trace (frozenAdjMatrix (frozenNeighborhood F)^(j+2)):ℕ):ℝ)≤
      T*(d:ℝ)^(j+2) := by
    unfold F
    rw [H.exterior]
    exact hTrace
  have h := actual_row_weighted_chord_tail H.A H.sym key.1 H.Base (actualGraphOutsideParity V k)
    d parity H.r uv H.data H.parity hZ hdLo hdHi H.degree H.room H.roomLower L K T hT hh
  dsimp only at h ⊢
  refine h.trans_eq ?_
  unfold staticChordTailBound
  ring

theorem staticActualCommonChordTailScore {k : ℕ} (hk : k<2) (d L K : ℕ) (T : ℝ) (hT : 0≤T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q : ℝ) (hq : 0≤q) (hq' : q≤1)
    (kept : StaticParityGraphType V k × (Sym2 V→Bool)→Bool)
    (hReady : ∀ x,kept x=true → Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) ∧
      StaticVisibleChordTrace d L K T (staticCappedKey d x))
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    (∑ G, staticCommonMass P G *
      (∑ b,maskWeight q b*(if kept (G,b) then staticObservedChordTailScore k d L K (G,b) else 0)))≤
      staticChordTailBound (Fintype.card V) d L T := by
  classical
  let vis (key : StaticCappedKey V) := decide (Nonempty (StaticObservationCertificate k d key) ∧
    StaticVisibleChordTrace d L K T key)
  apply uniformMatchingSection_independent_mask staticGraphEdgeCount P
    (maskWeight q) hP hMass (maskWeight_nonneg q hq hq') (maskWeight_total q)
    (staticCappedKey d) (fun y=>y.2.1) Prod.fst (fun _ _=>rfl) (fun _ _=>rfl)
    kept vis (staticObservedChordTailScore k d L K) _
    (fun _=>by unfold staticObservedChordTailScore frozenColouredChordTail; positivity)
    (staticChordTailBound_nonneg _ _ _ _ hT)
  · intro key h
    have H : Nonempty (StaticObservationCertificate k d key) ∧ StaticVisibleChordTrace d L K T key :=
      of_decide_eq_true h
    exact staticObservationCertificate_chordTail hk d L K T hT key (Classical.choice H.1) H.2 hZ hdLo hdHi
  · intro x hx
    exact decide_eq_true (hReady x hx)


abbrev RootChordStamp (V : Type*) := Σ _ : ℕ, Σ _ : V,List V×V

noncomputable def actualRootChordTailRoster {k : ℕ} (L K : ℕ) (G : StaticParityGraphType V k) :
    Finset (RootChordStamp V) :=
  (Finset.Ico L K).sigma (fun j=>Finset.univ.sigma (rowActualChordAt (parityGraphOutside G)
    (decodedRootRows G.1) j))

noncomputable def frozenRootChordTailRoster (F : Finset (Sym2 V)) (uv : Bool) (d parity L K : ℕ)
    (X : RowState V) : Finset (RootChordStamp V) :=
  (Finset.Ico L K).sigma (fun j=>Finset.univ.sigma (frozenRowChordAt F uv d parity j X))

theorem frozenRootChordTailRoster_le_coloured (F : Finset (Sym2 V)) (uv : Bool) (d parity L K : ℕ)
    (X : RowState V) :
    ((frozenRootChordTailRoster F uv d parity L K X).card:ℝ)≤frozenColouredChordTail F uv d parity L K X := by
  unfold frozenRootChordTailRoster frozenColouredChordTail
  simp_rw [Finset.card_sigma,Nat.cast_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.Ico L K)]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  exact_mod_cast frozenRowChordAt_card_le_colored F uv d parity j X x

theorem actualRootChordTail_mask_average {k : ℕ} (hk : k<2) (d L K : ℕ) (hL : 0<L)
    (G : StaticParityGraphType V k) (good : (Sym2 V→Bool)→Bool)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1) (hSmall : ((K:ℝ)+2)*q+ε≤1/2)
    (hGood : weightedTest (maskWeight q) (fun b=> !good b)≤ε)
    (hCap : ∀ b,good b=true → (staticCappedKey d (G,b)).2.2.2.2=true) :
    ((actualRootChordTailRoster L K G).card:ℝ)≤
      2*∑ b,maskWeight q b*(if good b then staticObservedChordTailScore k d L K (G,b) else 0) := by
  classical
  let A := parityGraphOutside G
  let sy := parityGraphOutside_sym G
  let X := decodedRootRows G.1
  let uv := decodedRootBridge G.1
  let parity := actualGraphRowParity k uv
  let Z := actualRootChordTailRoster L K G
  let cover (b : Sym2 V→Bool) :=
    if good b then frozenRootChordTailRoster (fullExposedEdges A sy b) uv d parity L K X else ∅
  let edges (p : RootChordStamp V) := actualWalkChordFreezeEdges p.2.2.1 p.2.1 p.2.2.2
  have hSpec (p : RootChordStamp V) (hp : p∈Z) :
      (edges p).card≤K+2 ∧ ∀ b,good b=true → (∀ e∈edges p,b e=false)→p∈cover b := by
    obtain ⟨hj,hR⟩ := Finset.mem_sigma.mp hp
    have hh := (Finset.mem_sigma.mp hR).2
    have hW := (fixedStartHostWalk_spec _ _ _ _).mp (Finset.mem_product.mp (Finset.mem_filter.mp hh).1).1
    have hJ : p.1<K := (Finset.mem_Ico.mp hj).2
    have hPos : 0<p.1 := hL.trans_le (Finset.mem_Ico.mp hj).1
    refine ⟨(actualWalkChordFreezeEdges_card_le _ hW).trans (by omega),?_⟩
    intro b hg hm
    have hCap' := staticCappedKey_cappedRows hk d G b (hCap b hg)
    have h := actualRowChord_visible_of_mask A sy X b uv d parity p.1 hPos p.2.1 p.2.2.1 p.2.2.2
      hh hm hCap'
    simp only [cover,hg,ite_true]
    exact Finset.mem_sigma.mpr ⟨hj,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,h⟩⟩
  have h := retained_roster_card_expectation (G:=Unit) (fun _=>1) (fun _=>zero_le_one)
    (fun _=>Z) (fun _=>cover) (fun _=>good) q ε hq hq' (fun _=>hGood) (fun _=>edges)
    (fun _ p hp=> (add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast (hSpec p hp).1) hq) _).trans hSmall)
    (fun _ p hp b hg hm=>(hSpec p hp).2 b hg hm)
  simp only [Finset.univ_unique,Finset.sum_singleton,one_mul] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun b _=>?_)) (by norm_num))
  apply mul_le_mul_of_nonneg_left _ (maskWeight_nonneg q hq hq' b)
  cases hb : good b
  · simp [cover,hb]
  · simp only [cover,hb,ite_true,staticObservedChordTailScore,staticCappedKey]
    exact frozenRootChordTailRoster_le_coloured _ _ _ _ _ _ _

theorem actualCommon_root_chord_tail {k : ℕ} (hk : k<2) (d L K : ℕ) (hL : 0<L)
    (T : ℝ) (hT : 0≤T)
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G) (hMass : ∑ G,P G≤1)
    (q ε : ℝ) (hq : 0≤q) (hq' : q≤1)
    (keptGraph : StaticParityGraphType V k→Bool)
    (goodMask : StaticParityGraphType V k→(Sym2 V→Bool)→Bool)
    (hReady : ∀ G b,keptGraph G=true → goodMask G b=true →
      Nonempty (StaticObservationCertificate k d (staticCappedKey d (G,b))) ∧
        StaticVisibleChordTrace d L K T (staticCappedKey d (G,b)))
    (hSmall : ((K:ℝ)+2)*q+ε≤1/2)
    (hGood : ∀ G,keptGraph G=true → weightedTest (maskWeight q) (fun b=> !goodMask G b)≤ε)
    (hZ : pinActivityCap (Fintype.card V)≤1/4)
    (hdLo : Real.sqrt (Fintype.card V)/2≤d)
    (hdHi : (d:ℝ)≤(18/25:ℝ)*Real.sqrt (Fintype.card V)) :
    staticCommonGatedMoment P keptGraph (fun G=>((actualRootChordTailRoster L K G).card:ℝ))≤
      2*staticChordTailBound (Fintype.card V) d L T := by
  let kept (x : StaticParityGraphType V k × (Sym2 V→Bool)) := keptGraph x.1 && goodMask x.1 x.2
  have hCert (x : StaticParityGraphType V k × (Sym2 V→Bool)) (hx : kept x=true) :
      Nonempty (StaticObservationCertificate k d (staticCappedKey d x)) ∧
        StaticVisibleChordTrace d L K T (staticCappedKey d x) := by
    have hh := Bool.and_eq_true_iff.mp hx
    exact hReady x.1 x.2 hh.1 hh.2
  have h := staticActualCommonChordTailScore hk d L K T hT P hP hMass q hq hq' kept hCert hZ hdLo hdHi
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
      (Classical.choice (hReady G b hg hb).1).cap
    have hR := actualRootChordTail_mask_average hk d L K hL G (goodMask G) q ε hq hq' hSmall (hGood G hg) hCap
    simp only [hg,ite_true,kept,Bool.true_and]
    rw [mul_comm (2:ℝ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hR.trans_eq (mul_comm _ _)) hW

end JSP960.BookPrivateCavity.SameM
