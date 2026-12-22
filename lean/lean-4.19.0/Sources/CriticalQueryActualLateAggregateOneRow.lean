module

public import CriticalQueryActualLateFixedHostSupport
public import CriticalQueryActualLateMaskRowJoin
public import CriticalQueryActualLateMaskMultiJoin
public import CriticalQueryActualLateEmptyMask
public import CriticalQueryActualLateProcessedLateTriples
public import CriticalQueryActualLateOneOrdinalScore
public import CriticalQueryActualLateShallowPopRows
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem finite_path_mean_le_positive {X : Type*} [Fintype X] (P : FiniteLaw X) (f g : X→ℝ)
    (h : ∀ x,0<P.mass x→f x≤g x) : pathMean P f≤pathMean P g := by
  unfold pathMean
  apply sum_le_sum
  intro x _
  by_cases hp : 0<P.mass x
  · exact mul_le_mul_of_nonneg_left (h x hp) hp.le
  · simp only [le_antisymm (le_of_not_gt hp) (P.nonneg x),zero_mul,le_refl]

omit [Fintype V] [DecidableEq V] in
theorem finite_path_mean_sum {X I : Type*} [Fintype X] (P : FiniteLaw X) (S : Finset I)
    (f : X→I→ℝ) : pathMean P (fun x=>∑ i∈S,f x i)=∑ i∈S,pathMean P (fun x=>f x i) := by
  unfold pathMean
  simp_rw [mul_sum]
  rw [sum_comm]

omit [Fintype V] [DecidableEq V] in
theorem finite_path_mean_add {X : Type*} [Fintype X] (P : FiniteLaw X) (f g : X→ℝ) :
    pathMean P (fun x=>f x+g x)=pathMean P f+pathMean P g := by
  unfold pathMean
  simp only [mul_add,sum_add_distrib]

omit [Fintype V] [DecidableEq V] in
theorem finite_path_mean_factor {X : Type*} [Fintype X] (P : FiniteLaw X) (a : ℝ) (f : X→ℝ) :
    pathMean P (fun x=>a*f x)=a*pathMean P f := by
  unfold pathMean
  simp only [mul_sum,mul_left_comm]

omit [Fintype V] [DecidableEq V] in
theorem finite_path_mean_const {X : Type*} [Fintype X] (P : FiniteLaw X) (a : ℝ) :
    pathMean P (fun _=>a)=a := by rw [pathMean,←sum_mul,P.total,one_mul]

def literalMaskNumericalBill (n mark : ℕ) (D B old Λ degreeErr : ℝ) : ℝ :=
  (mark:ℝ)*((4/D)*((n:ℝ)*Λ)+(4*B/D^2)*(degreeErr+old))+
    (5/2)*(mark:ℝ)^2*((4/D)*Λ+32*B^2/D^2)

def actualLiteralMaskCombinedDebt (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (W r depth radius : ℕ) (d : V) (D β : ℝ) (hD : 0≤D) (hβ : β≤1)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) : ℝ :=
  let P := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a
  let Q := mapLaw P (actualLateMaskMarkSet G W r depth radius d h a)
  let R := actualLateMaskRawLaw G W r depth radius d D β hD hβ h a
  halfMassL1 Q (mapLaw R singletonMark)+markMultiWeight Q

omit [Fintype V] [DecidableEq V] in
theorem ordinal_prior_slot_count {W : ℕ} (h : List (IntegerAction W))
    (x : Fin (ordinalFromCounts h).known) (hx : x.val=ordinalPopCount h) :
    (ordinalPast (ordinalFromCounts h) x).card≤h.length := by
  have hSet : ordinalPast (ordinalFromCounts h) x=Iio x := by
    ext i
    simp [ordinalPast]
  rw [hSet,Fin.card_Iio,hx]
  have hN (h : List (IntegerAction W)) : ordinalPopCount h≤h.length := by
    induction h with
    | nil => rfl
    | cons a h ih => cases a <;> simp only [ordinalPopCount,List.length_cons] <;> omega
  exact hN h

set_option maxHeartbeats 1000000 in
theorem actual_literal_mask_full_row_expectation
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (n depth radius : ℕ) (hDeep : 2≤depth)
    (a : Path (IntegerAction W) n) (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (hCount : 0<(pathLaw (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))
      [] n).mass a)
    (hLen : n<Wh.K)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (s : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1)
    (hRadius : 12*(s+1)≤radius)
    (D β : ℝ) (hD : 8≤D) (hDMean : D=FixedRawHostWindow.mean G)
    (hβ : 0≤β) (hβ1 : β≤1) (hM : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤D/4)
    (m : Fin (W+3))
    (hAct : ordinalCountActionGood (ordinalFromCounts (finalHistory n [] a)) Wh.cap (some m))
    (hMass : ((lateOrdinalSurplusMask Wh.r depth radius (finalHistory n [] a) (some m)).card:ℝ)*
      Wh.B/D≤β) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let Q := orderedFixedReferenceCounts G T W n [] a
    let row := fun b : Path (OrderedArrival W V) n=>finalHistory n [] (zipCountLabels n a b)
    let Λ := frozenLiteralTripleBudget G Wh s
    let δ := oneOrdinalScoreFactor s*((∑ x,|degreeReal G x-D|)/(Fintype.card V:ℝ))
    pathMean Q (fun b=>actualLiteralMaskCombinedDebt G T W Wh.r depth radius d D β
      (by linarith : 0≤D) hβ1 (row b) (some m))≤
      literalMaskNumericalBill n (lateOrdinalSurplusMask Wh.r depth radius (finalHistory n [] a) (some m)).card
        D Wh.B ((Wh.K*Wh.B+Wh.K:ℕ):ℝ) Λ δ := by
  classical
  let T := initCanonical (univ : Finset V) Wh.r hr
  let Q := orderedFixedReferenceCounts G T W n [] a
  let row := fun b : Path (OrderedArrival W V) n=>finalHistory n [] (zipCountLabels n a b)
  let lab := fun b=>chronologicalOrderedBirths (row b)
  let C := finalHistory n [] a
  let F := ordinalFromCounts C
  let E := lateLocalRetainedMask Wh.r depth radius C m
  let S := lateOrdinalSurplusMask Wh.r depth radius C (some m)
  let Λ := frozenLiteralTripleBudget G Wh s
  let δ := oneOrdinalScoreFactor s*((∑ x,|degreeReal G x-D|)/(Fintype.card V:ℝ))
  let p0 := ordinalPopCount C
  have hScript := literal_reference_good_full_script Wh.r Wh.cap p hp hp1 n [] a hCount
  have hList := ordinal_count_list_good_of_script Wh.cap n [] a True.intro hScript
  have hk : p0<F.known := by
    have hQ := ordinal_count_good_yields_queue_suffix Wh.cap C hList
    by_contra hh
    have hz : F.known-p0=0 := by omega
    exact hAct.1 (by rw [hQ.2,hz]; simp)
  let x : Fin F.known := ⟨p0,hk⟩
  let code := lateLocalMaskCode m E
  have hMask : E.map (lateLocalPositionEmbedding m)=S := late_local_mask_maps_to_ordinal_mask _ _ _ _ _
  have hCard : E.card=S.card := by rw [←hMask,card_map]
  have hMem (i : ↥E) : code i∈S := by
    rw [←hMask]
    exact mem_map.mpr ⟨i.val,i.property,rfl⟩
  have hPos (i : ↥E) := literal_surplus_mask_positional Wh.r depth radius C m (code i) (hMem i)
  let y : ↥E→Fin F.known := fun i=>⟨i.val.2.val,(hPos i).2.2.1⟩
  have hFar (i : ↥E) : (y i).val∉ordinalClosedBall F (12*(s+1)) x.val :=
    fun hh=>(hPos i).2.2.2.1 (ordinal_closed_ball_mono F hRadius x.val hh)
  have hOrder (i : ↥E) : x<y i := (hPos i).2.1
  have hRows (b) (hb : 0<Q.mass b) :=
    fixed_count_support_has_all_literal_invariants G Wh W d hr p hp hp1 n hLen.le a b hCount hb
  have hC (b) : (row b).map Prod.fst=C := finalHistory_zipped_counts n [] a b
  have hPE (b) (hb : 0<Q.mass b) : F.known=(lab b).length ∧ physicalProcessedOrdinals G T W (row b) := by
    have hI := (hRows b hb).1
    have hL := hI.1.aligned.1
    rw [hC b] at hL
    exact ⟨hL,hI.2.2.2⟩
  let col := fun b i=>∑ v∈(orderedFineCursor G T W (row b)).state.processed,
    (tripleCodegree G ((lab b).getD x.val d) ((lab b).getD (y i).val d) v:ℝ)
  let Vb := fun b=>|degreeReal G ((lab b).getD x.val d)-D|
  let pair := fun b (e : ↥E×↥E)=>if e.1.val.1=e.2.val.1 then
    (4/D)*(tripleCodegree G ((lab b).getD x.val d) ((lab b).getD (y e.1).val d)
      ((lab b).getD (y e.2).val d):ℝ) else 32*(Wh.B:ℝ)^2/D^2
  have hD₀ : 0<D := by linarith
  have hOld : 0≤((Wh.K*Wh.B+Wh.K:ℕ):ℝ) := by positivity
  have hΛ : 0≤Λ := by unfold Λ frozenLiteralTripleBudget; positivity
  have hδ : 0≤δ := by unfold δ oneOrdinalScoreFactor; positivity
  have hCol (i : ↥E) : pathMean Q (fun b=>col b i)≤(n:ℝ)*Λ := by
    have h := fixed_count_old_surplus_triples_mean G Wh T W d [] n a
      (pair_replay_initial_full_host G W d Wh.r Wh.cap hr) (by simpa using hLen.le) hScript hHalfRoot
      hHalfChild rfl s hMix x (y i) rfl (hOrder i) (hFar i) hPE
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ hΛ
    have hN := ordinal_prior_slot_count C x rfl
    have hLn : C.length=n := by simp [C,length_finalHistory_ordinal]
    rw [hLn] at hN
    exact_mod_cast hN
  have hDeg : pathMean Q Vb≤δ :=
    actual_empty_replay_one_ordinal_host_mean G Wh W d hr n a hLen.le hScript hHalfRoot hHalfChild
      s hMix (fun v=>|degreeReal G v-D|) (fun _=>abs_nonneg _) x
  have hPairs (e : ↥E×↥E) (he : e∈(univ : Finset ↥E).offDiag) :
      pathMean Q (fun b=>pair b e)≤(4/D)*Λ+32*(Wh.B:ℝ)^2/D^2 := by
    by_cases hh : e.1.val.1=e.2.val.1
    · have hneq : y e.1≠y e.2 := by
        intro hY
        have hh' : e.1.val.2=e.2.val.2 := Fin.ext (congrArg (Fin.val : Fin F.known→ℕ) hY)
        exact (mem_offDiag.mp he).2.2 (Subtype.ext (Prod.ext hh hh'))
      have hP := fixed_count_literal_far_triple_mean G Wh T W d [] n a
        (pair_replay_initial_full_host G W d Wh.r Wh.cap hr) (by simpa using hLen.le) hScript hHalfRoot hHalfChild
        rfl s hMix x (y e.1) (y e.2) (hOrder e.1).ne (hOrder e.2).ne hneq (hFar e.1)
        (fun b hb=>⟨(hPE b hb).1,(hPE b hb).2.1⟩)
      unfold pair
      simp only [ite_eq_left hh]
      rw [finite_path_mean_factor]
      exact (mul_le_mul_of_nonneg_left hP (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · unfold pair
      simp only [ite_eq_right hh]
      rw [finite_path_mean_const]
      exact le_add_of_nonneg_left (by positivity)
  let rowCol := fun b (i : ↥E)=>
    (4/D)*col b i+(4*(Wh.B:ℝ)/D^2)*(Vb b+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))
  let bill := fun b=>
    (∑ i : ↥E,rowCol b i)+
      (5/2)*∑ e∈(univ : Finset ↥E).offDiag,pair b e
  have hpoint (b) (hb : 0<Q.mass b) :
      actualLiteralMaskCombinedDebt G T W Wh.r depth radius d D β (by linarith) hβ1 (row b) (some m)≤bill b := by
    by_cases he : E=∅
    · have hS : S=∅ := by rw [←hMask,he,map_empty]
      have hZ := literal_empty_mask_cost_zero G W Wh.r depth radius d D β (by linarith) hβ hβ1
        (row b) (some m) (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W (row b))) (some m))
        (by rw [hC b]; exact hS)
      unfold actualLiteralMaskCombinedDebt
      dsimp only at hZ ⊢
      rw [hZ.1,hZ.2,zero_add]
      unfold bill
      apply add_nonneg
      · apply sum_nonneg
        intro i _
        unfold rowCol col Vb
        positivity
      · apply mul_nonneg (by norm_num)
        apply sum_nonneg
        intro i _
        unfold pair
        split <;> positivity
    · have hI := (hRows b hb).1
      have hC' : ordinalCountActionGood (ordinalFromCounts ((row b).map Prod.fst)) Wh.cap (some m) := by
        rw [hC b]
        exact hAct
      have hK' : (row b).length<Wh.K := by simpa [row,length_finalHistory_ordinal] using hLen
      obtain ⟨u,us,hNow,hGen,hX,hm,hDiff⟩:=literal_late_admissible_row_addresses G Wh T W d (row b)
        hI (hRows b hb).2.2 hK' m hC' depth radius hDeep (by rw [hC b]; exact ne_empty_iff_nonempty.mp he)
      have hRoom := literal_late_room_from_physical_host G Wh T W d (row b) hI hK'.le (hDMean ▸ hM) u us hNow
      rw [←hDMean] at hRoom
      have hCap' : ((lateOrdinalSurplusMask Wh.r depth radius ((row b).map Prod.fst) (some m)).card:ℝ)*Wh.B/D≤β := by
        rw [hC b]; exact hMass
      have h1 := literal_actual_mask_one_row_full_bill G Wh T W depth radius d D β hD hβ1 (row b) u us
        hNow hGen hI (hRows b hb).2.1 hK'.le hRoom m hm hX hDiff hCap'
      have h2 := literal_actual_mask_one_row_multimark_bill G Wh T W depth radius d D hD (row b) u us
        hNow hRoom m hm hDiff
      dsimp only at h1 h2
      rw [hC b] at h1 h2
      rw [hX,hC b] at h1 h2
      unfold actualLiteralMaskCombinedDebt
      change _≤_
      exact (add_le_add h1 h2).trans_eq (by unfold bill rowCol col pair Vb y x p0 lab E; dsimp only; ring)
  apply (finite_path_mean_le_positive Q _ bill hpoint).trans
  unfold bill
  rw [finite_path_mean_add,finite_path_mean_sum Q (univ : Finset ↥E) rowCol,
    finite_path_mean_factor Q (5/2:ℝ) (fun b=>∑ e∈(univ : Finset ↥E).offDiag,pair b e),
    finite_path_mean_sum Q (univ : Finset ↥E).offDiag pair]
  have hA : (∑ i : ↥E,pathMean Q (fun b=>rowCol b i))≤
      (E.card:ℝ)*((4/D)*((n:ℝ)*Λ)+(4*(Wh.B:ℝ)/D^2)*(δ+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))) := by
    calc
      _≤∑ _i : ↥E,((4/D)*((n:ℝ)*Λ)+(4*(Wh.B:ℝ)/D^2)*(δ+((Wh.K*Wh.B+Wh.K:ℕ):ℝ))) := by
        apply sum_le_sum
        intro i _
        unfold rowCol
        rw [finite_path_mean_add,finite_path_mean_factor,finite_path_mean_factor,finite_path_mean_add,finite_path_mean_const]
        exact add_le_add (mul_le_mul_of_nonneg_left (hCol i) (by positivity))
          (mul_le_mul_of_nonneg_left (add_le_add_left hDeg _) (by positivity))
      _=_ := by simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hB : (∑ e∈(univ : Finset ↥E).offDiag,pathMean Q (fun b=>pair b e))≤
      (E.card:ℝ)^2*((4/D)*Λ+32*(Wh.B:ℝ)^2/D^2) := by
    apply (sum_le_sum hPairs).trans
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hCard : (univ : Finset ↥E).offDiag.card≤E.card^2 := by
      simp only [offDiag_card,card_univ,Fintype.card_coe,pow_two]
      exact Nat.sub_le _ _
    exact_mod_cast hCard
  unfold literalMaskNumericalBill
  change _≤(S.card:ℝ)*_+(5/2)*(S.card:ℝ)^2*_
  rw [←hCard]
  exact add_le_add hA ((mul_le_mul_of_nonneg_left hB (by norm_num)).trans_eq (by ring))

#print axioms actual_literal_mask_full_row_expectation
end
end JSP960.CriticalQuery.FixedSample

