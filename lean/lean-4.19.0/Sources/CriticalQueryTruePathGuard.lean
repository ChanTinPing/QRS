module

public import CriticalQueryTrueVisibleWidthDecode
@[expose] public section

/-! Width-controlled actual read histories have the exact canonical
rate caps and the positive unmarked floors used by the common oracle. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_rank_guards_from_physical_width
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (hr : r≤(univ : Finset V).card)
    (K Δ J B W : ℕ) (tr : Path (Arrival (V:=V)) K)
    {S : Finset V} (C : TrueChronology G univ S K) (hSr : S.card=r)
    (x0 : V) (p h c a M : ℝ) (hp : 0≤p) (hh : 0<h) (hc : 0≤c)
    (hB : 0<B) (hWJ : W≤(J+1)*B) (hKW : K+W<r)
    (hGap : max r Δ+K*(Δ+1)<Fintype.card V)
    (hDeg : ∀ x,(hostHits G x univ).card≤Δ) (hMindeg : ∀ x,a≤degreeReal G x)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤c)
    (hSample : ∀ x,((hostHits G x S).card:ℝ)≤M) :
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((Δ:ℝ)+1)
    let u := (r:ℝ)/N
    let d := ((K:ℝ)+W+u*((K:ℝ)*((Δ:ℝ)+1)))/H
    let qmax := (r:ℝ)/H
    let m := r-(K+W)
    let T := initCanonical (univ : Finset V) r hr
    h≤(m:ℝ)*p-(r:ℝ)*p^2*W →
    h≤(a-((K:ℝ)*c+M)-(W:ℝ)*c)*((m:ℝ)/N) →
    (∀ i : Fin K,
      C.state i.val=(truePathCursor G T K tr i.val).state ∧
      (truePathCursor G T K tr i.val).quota=(S∩(truePathCursor G T K tr i.val).state.unseen).card ∧
      (pathReadAt K [] tr i).2=fifoArrival (C.obs i.val)) →
    (∀ i≤K,(active (C.state i).queue).length≤W) →
    ∀ i : Fin K,trueRankPoissonReadGuard G T r J B W p h (pathReadAt K [] tr i).1 ∧
      H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) ∧
      cursorQ (truePathCursor G T K tr i.val)≤qmax ∧
      |cursorQ (truePathCursor G T K tr i.val)-u|≤d ∧
      (active (truePathCursor G T K tr i.val).state.queue).length≤W := by
  dsimp only
  intro hRef hUnmark hAlign hWidths i
  let N : ℝ := Fintype.card V
  let H := N-(K:ℝ)*((Δ:ℝ)+1)
  let u := (r:ℝ)/N
  let T := initCanonical (univ : Finset V) r hr
  let hist := (pathReadAt K [] tr i).1
  let U := canonicalHistory G T hist
  have hU : truePathCursor G T K tr i.val=U := by simp only [truePathCursor,dite_eq_left i.isLt,U,hist]
  obtain ⟨hSame,hQuota,_⟩ := hAlign i
  rw [hU] at hSame hQuota
  have hW : (active U.state.queue).length≤W := by rw [←hSame]; exact hWidths i i.isLt.le
  have hPop : (max r Δ)+K*(Δ+1)<Fintype.card V := hGap
  have hK0 : K*(Δ+1)<Fintype.card V := by omega
  have hCaps := real_cursor_rate_caps G S C U i hSame hQuota W Δ hW hDeg hK0 u
  dsimp only at hCaps
  rw [hSr] at hCaps
  have he : |(r:ℝ)/N-u|=0 := abs_eq_zero.mpr (sub_self _)
  rw [he,zero_add] at hCaps
  have hBound := C.true_exposed_card_bound (subset_univ _) i.val i.isLt.le Δ (fun x _=>hDeg x)
  unfold trueExposed at hBound
  rw [hSame,card_univ] at hBound
  have hMUL := Nat.mul_le_mul_right (Δ+1) i.isLt.le
  have hN : Fintype.card V ≤ U.state.unseen.card+K*(Δ+1) := by omega
  have hPopH : H≤(U.state.unseen.card:ℝ) := by
    dsimp [H,N]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast hN
  rw [hU]
  refine ⟨?_,hPopH,hCaps.1,hCaps.2,hW⟩
  change trueRankPoissonReadGuard G T r J B W p h hist
  apply actual_rank_read_guard_from_quota G T hist r J B W (r-(K+W)) p h c (a-((K:ℝ)*c+M))
    hB hp hh hc (S:=S)
  · have hDec := actual_visible_state_under_path_width G univ r hr K tr C (subset_univ _) W (rankBin J B)
        (fun j=>(hAlign j).1) (fun j=>(hAlign j).2.2) hWidths i.val i.isLt.le
    rw [history_prefix_eq_preread K [] tr i,hSame] at hDec
    exact hDec
  · exact hSame ▸ C.invariant (subset_univ _) i.val i.isLt.le
  · exact hW
  · exact hWJ
  · have hLow := C.true_remaining_quota_lower (subset_univ _) i.val i.isLt.le W (hSame.symm ▸ hW)
    rw [hSr,hSame,←hQuota] at hLow
    exact (Nat.sub_le_sub_left (Nat.add_le_add_right i.isLt.le W) r).trans hLow
  · exact Nat.sub_pos_of_lt hKW
  · rw [hQuota,←hSame,←hSr]; exact C.true_retained_quota_count (subset_univ _) i.val i.isLt.le
  · exact lt_of_le_of_lt (le_max_left _ _) (show max r Δ<U.state.unseen.card by omega)
  · intro x
    have hSub : hostHits G x U.state.unseen⊆hostHits G x univ :=
      filter_subset_filter _ (subset_univ _)
    exact ((card_le_card hSub).trans (hDeg x)).trans_lt
      ((le_max_right _ _).trans_lt (show max r Δ<U.state.unseen.card by omega))
  · intro x old hX
    change U.state.queue.current=x::old at hX
    have hX' : C.parent x0 i.val=x := by simp [parent,active,hSame,hX]
    have hi := (canonical_host_pop_head G C U i hSame x old hX).1
    have hLoss := true_missing_candidate_cap C (subset_univ _) x0 i.val hi c M hCode hc
      (by rw [hX']; exact hSample x)
    rw [hX',hSame] at hLoss
    have hSub : hostHits G x U.state.unseen⊆hostHits G x univ :=
      filter_subset_filter _ (subset_univ _)
    rw [card_sdiff_of_subset hSub,Nat.cast_sub (card_le_card hSub)] at hLoss
    change degreeReal G x-((hostHits G x U.state.unseen).card:ℝ)≤(K:ℝ)*c+M at hLoss
    linarith only [hLoss,hMindeg x]
  · exact hCode
  · exact hRef
  · exact hUnmark

#print axioms actual_rank_guards_from_physical_width
end
end JSP960.CriticalQuery.Predictable
