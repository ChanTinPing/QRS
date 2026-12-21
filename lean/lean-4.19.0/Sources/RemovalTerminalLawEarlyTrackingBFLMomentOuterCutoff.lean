module

public import RemovalTerminalLawEarlyTrackingBFLMomentOuterTail
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bfl_outer_scale_at_cutoff (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (N p : ℝ) (hN : 1≤N) (hp : 0≤p) (hcut : 1≤N^(M-2)*p^(2*M)) :
    N≤N^(bflOuterFree s.last y).card*p^(bflOuterEdges s y).card := by
  let r := (bflOuterEdges s y).card
  let h := (bflOuterFree s.last y).card
  have hExp : 2*M+(M-2)*r≤2*M*h := bfl_outer_backward_exponent M hM w s ht hB hmax y hy
  have hN₀ : 0≤N := by linarith
  have hS₀ : 0≤N^h*p^r := by positivity
  have hpow : N^(2*M)≤(N^h*p^r)^(2*M) := by
    calc
      _ = N^(2*M)*1 := by ring
      _ ≤ N^(2*M)*(N^(M-2)*p^(2*M))^r :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ hcut) (pow_nonneg hN₀ _)
      _ = N^(2*M+(M-2)*r)*p^((2*M)*r) := by
        rw [mul_pow,←pow_mul,←pow_mul,pow_add]
        ring
      _ ≤ N^((2*M)*h)*p^((2*M)*r) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN hExp) (pow_nonneg hp _)
      _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm h (2*M),Nat.mul_comm r (2*M)]
  exact (pow_le_pow_iff_left₀ hN₀ hS₀ (show 2*M≠0 by omega)).mp hpow

theorem bflOuter_free_le_threeM (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (y : ℕ) : (bflOuterFree s.last y).card≤3*M := by
  have ht' := (ladder_count_exponents s w ht).1
  have hl := BFLBoundedWord_length_le M hM hB
  have hc : (bflOuterFree s.last y).card≤(Finset.Ico 2 s.last).card :=
    Finset.card_le_card (Finset.erase_subset _ _)
  rw [Nat.card_Ico] at hc
  omega

theorem bflOuter_pin_scale_from_cutoff (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (N p a : ℝ) (hN : 1≤N) (hp : 0≤p) (ha : 1≤a) (ha' : a^(3*M)≤N)
    (hcut : 1≤N^(M-2)*p^(2*M)) :
    a^(bflOuterFree s.last y).card≤
      N^(bflOuterFree s.last y).card*p^(bflOuterEdges s y).card :=
  (pow_le_pow_right₀ ha (bflOuter_free_le_threeM M hM w s ht hB y)).trans
    (ha'.trans (bfl_outer_scale_at_cutoff M hM w s ht hB hmax y hy N p hN hp hcut))

theorem bflTypedPinRoster_live_eq (s : LadderState) (y N : ℕ) (rho : ℕ→Fin N)
    (ed : Fin (s.last+1)×Fin (s.last+1)) (u : Fin N×Fin N) (g : Graph) :
    liveRootedExtensions (bflTypedPinRoster s y N rho ed u) (bflOuterTestEdges s y) g=
      bflOuterPinnedCopies s y N rho g (bflEdgePairEmbedding s ed) (canonicalEdge u.1.val u.2.val) := by
  classical
  ext f
  simp only [liveRootedExtensions,bflTypedPinRoster,bflOuterPinnedCopies,Finset.mem_filter]
  have H : bflTypedImage f ed=canonicalEdge (bflVertex s f (bflEdgePairEmbedding s ed).1)
      (bflVertex s f (bflEdgePairEmbedding s ed).2) := by
    have hV (i : Fin (s.last+1)) : bflVertex s f i.val = (f i).val := by
      rw [bflVertex,dite_eq_left i.isLt]
    exact congrArg₂ canonicalEdge (hV ed.1).symm (hV ed.2).symm
  rw [H]
  tauto

set_option maxHeartbeats 1000000 in
theorem bflOuter_pin_tail_at_cutoff
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) (N : ℕ) (rho : ℕ→Fin N)
    (ed target : Edge) (he : ed∈bflOuterEdges s y)
    (htarget : target.1≤target.2 ∧ target.2<N)
    (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (m₀ δ K a b : ℝ) (n j : ℕ) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K)
    (ha : 1≤a) (ha' : a^(3*M)≤(N:ℝ)) (hb : 0<b)
    (hcut : 1≤(N:ℝ)^(M-2)*((m₀-3*(n:ℝ))/m₀)^(2*M))
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ)
    let p := m/m₀
    let r := (bflOuterEdges s y).card
    let h := (bflOuterFree s.last y).card
    let B := (2:ℝ)^h*(2+j*(s.last+1):ℕ)^h*((N:ℝ)^h*p^r/a)
    let e := 2*δ*(Real.log m₀-Real.log m)+(j*r:ℕ)/(K*m^2)+3/m
    guardedHostMean T good
      (fun G => if b≤((bflOuterPinnedCopies s y N rho G ed target).card:ℝ) then 1 else 0) n 0 g≤
      Real.exp ((j*r:ℕ)*e)*(B/b)^j := by
  classical
  let u : Fin N×Fin N := (⟨target.1,lt_of_le_of_lt htarget.1 htarget.2⟩,⟨target.2,htarget.2⟩)
  have hcanon : canonicalEdge u.1.val u.2.val=target := by
    change (min target.1 target.2,max target.1 target.2)=target
    rw [min_eq_left htarget.1,max_eq_right htarget.1]
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 ht).1
  have HE : ed∈(bflTypedOuterEdges s y).map (bflEdgePairEmbedding s) := by rwa [bflTypedOuterEdges_map s hs y]
  obtain ⟨ed',hed',hcast⟩ := Finset.mem_map.mp HE
  have hN : (1:ℝ)≤N := by exact_mod_cast htarget.2.pos
  have hp : 0≤(m₀-3*(n:ℝ))/m₀ := div_nonneg hm.le (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have H := bflOuter_typed_pin_tail M hM w s ht hB hmax y hy hye N rho ed' hed' u T g good
    m₀ δ K a b n j hm hδ hK ha hb (bflOuter_pin_scale_from_cutoff M hM w s ht hB hmax y hy
      N _ a hN hp ha ha' hcut) hg
  have H' (G : Graph) : rootedExtCount (bflTypedPinRoster s y N rho ed' u) (bflOuterTestEdges s y) G=
      ((bflOuterPinnedCopies s y N rho G ed target).card:ℝ) := by
    rw [rootedExtCount,bflTypedPinRoster_live_eq,hcast,hcanon]
  simpa only [H'] using H

end JSP960.RemovalTerminalLaw
