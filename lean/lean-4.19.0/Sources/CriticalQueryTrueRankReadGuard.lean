module

public import CriticalQueryTrueCanonicalWidthTail
public import CriticalQueryTrueTFExplicitBill
@[expose] public section

/-! A deterministic sufficient condition for the actual rank-bin read guard.
Only the decoded width and discovered count enter the reference rates. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_rank_read_guard_from_quota
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (hist : List (Arrival (V:=V))) (r J B W m : ℕ) (p h C a : ℝ)
    (hB : 0<B) (hp : 0≤p) (hh : 0<h) (hC : 0≤C)
    {S : Finset V} :
    let U := canonicalHistory G T hist
    let N := (Fintype.card V:ℝ)
    visibleFIFOState (readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) hist)=stateSize U.state →
    liveInvariant G S U.state →
    (active U.state.queue).length≤W → W≤(J+1)*B →
    m≤U.quota → 0<m → U.quota=r-(knownRetained U.state).card →
    r<U.state.unseen.card →
    (∀ x : V,(hostHits G x U.state.unseen).card<U.state.unseen.card) →
    (∀ (x : V) old,U.state.queue.current=x::old → a≤((hostHits G x U.state.unseen).card:ℝ)) →
    (∀ x y : V,x≠y→codegreeOff G y x≤C) →
    h≤(m:ℝ)*p-(r:ℝ)*p^2*W →
    h≤(a-(W:ℝ)*C)*((m:ℝ)/N) →
    trueRankPoissonReadGuard G T r J B W p h hist := by
  dsimp only
  intro hDecode hInv hWidth hCapacity hQuota hm hCount hRoom hHost hCand hCode hNoneRef hNoneTrue
  let U := canonicalHistory G T hist
  let N : ℝ := Fintype.card V
  change visibleFIFOState _=stateSize U.state at hDecode
  change r < U.state.unseen.card at hRoom
  unfold trueRankPoissonReadGuard
  refine ⟨hDecode,?_⟩
  change (match U.state.queue.current with
    | [] => U.state.queue.next=[]
    | x::old => TrueRankPopGate G T r J B W p h hist x old)
  cases hQ : U.state.queue.current with
  | nil => exact hInv.2.2.2.2.2.2.2 hQ
  | cons x old =>
    let A := old++U.state.queue.next
    have hShape : active U.state.queue=x::A := by simp only [active,hQ,List.cons_append,A]
    have hNd := hInv.1
    change (active U.state.queue).Nodup at hNd
    rw [hShape] at hNd
    have hAl : A.length≤W := by
      change (active U.state.queue).length≤W at hWidth
      rw [hShape,List.length_cons] at hWidth
      omega
    have hA : A.length≤(J+1)*B := hAl.trans hCapacity
    have hX : x∉A.toFinset := by
      simpa only [List.mem_toFinset] using (List.nodup_cons.mp hNd).1
    have hAnn : (∑ j : Fin (J+1),(rankBinSize B A.length j:ℝ))≤W := by
      have hp := rankBinParts_total B hB A (List.nodup_cons.mp hNd).2 hA
      simp only [rankBinPart_length] at hp
      exact_mod_cast (hp.trans_le hAl)
    have hN : 0<N := by
      have hcard : U.state.unseen.card≤Fintype.card V := card_le_univ _
      have hPos : 0<Fintype.card V := by omega
      change 0 < (Fintype.card V:ℝ)
      exact_mod_cast hPos
    have hFloor : m≤r-(knownRetained U.state).card := hCount ▸ hQuota
    have hSum : (∑ j : Fin (J+1),(r:ℝ)*p^2*(rankBinSize B A.length j:ℝ))≤(r:ℝ)*p^2*W := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hAnn (by positivity)
    have hRefMass : (r:ℝ)*p^2*W≤((r-(knownRetained U.state).card:ℕ):ℝ)*p := by
      have hy := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFloor : (m:ℝ)≤_) hp
      linarith only [hNoneRef,hh,hy]
    have hu : U.quota≤r := by rw [hCount]; exact Nat.sub_le ..
    have hScene : (stateSize U.state).1-1=A.length := by
      unfold stateSize
      rw [hShape,List.length_cons,Nat.add_sub_cancel]
    have hLow : 0≤(m:ℝ)/N := by positivity
    have hTrueRate : (m:ℝ)/N≤(U.quota:ℝ)/U.state.unseen.card := by
      have hcard : (U.state.unseen.card:ℝ)≤N := Nat.cast_le.mpr (card_le_univ _)
      have hPop : 0<(U.state.unseen.card:ℝ) := Nat.cast_pos.mpr (by omega)
      exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hQuota) hN.le).trans
        (div_le_div_of_nonneg_left (by positivity) hPop hcard)
    refine ⟨hNd,hA,hm.trans_le hQuota,hu.trans_lt hRoom,hHost x,?_,?_,?_⟩
    · dsimp only
      rw [hDecode,hScene]
      exact hSum.trans hRefMass
    · dsimp only
      rw [hDecode]
      apply hNoneRef.trans
      apply shared_oracle_none_lower r p hp
      · rw [hScene]
        exact hAnn
      · exact Nat.cast_le.mpr hFloor
    · dsimp only
      exact hNoneTrue.trans (true_visible_unmarked_lower_from_candidates G x U.state.unseen A.toFinset hX
        (rankBin J B A) C W a ((U.quota:ℝ)/U.state.unseen.card) ((m:ℝ)/N) hC
        (Nat.cast_le.mpr ((List.toFinset_card_le A).trans hAl)) (hCand x old hQ)
        (fun y hy=>hCode x y (by rintro rfl; exact hX hy)) hLow hTrueRate)

#print axioms actual_rank_read_guard_from_quota
end
end JSP960.CriticalQuery.Predictable
