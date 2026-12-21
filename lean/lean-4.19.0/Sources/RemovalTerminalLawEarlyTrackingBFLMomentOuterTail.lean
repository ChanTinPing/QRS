module

public import RemovalTerminalLawEarlyTrackingBFLMomentOuterPin
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1000000 in
/-- Fixed-cut tail for a real outer pin, using only the common codegree
guard and a deterministic loss of scale for every nonempty overlap. -/
theorem bflOuter_typed_pin_tail
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (s : LadderState) (ht : ladderRun emptyLadder w=some s) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,s.last)∈s.edges)
    (hye : w[y-1]?≠some .escape) (N : ℕ) (rho : ℕ→Fin N)
    (ed : Fin (s.last+1)×Fin (s.last+1)) (he : ed∈bflTypedOuterEdges s y)
    (u : Fin N×Fin N) (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop)
    (m₀ δ K a b : ℝ) (n j : ℕ) (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K)
    (ha : 1≤a) (hb : 0<b)
    (hscale : a^(bflOuterFree s.last y).card≤
      (N:ℝ)^(bflOuterFree s.last y).card*((m₀-3*(n:ℝ))/m₀)^(bflOuterEdges s y).card)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) :
    let m := m₀-3*(n:ℝ)
    let p := m/m₀
    let r := (bflOuterEdges s y).card
    let h := (bflOuterFree s.last y).card
    let A := bflTypedPinRoster s y N rho ed u
    let S := bflOuterTestEdges s y (N:=N)
    let B := (2:ℝ)^h*(2+j*(s.last+1):ℕ)^h*((N:ℝ)^h*p^r/a)
    let e := 2*δ*(Real.log m₀-Real.log m)+(j*r:ℕ)/(K*m^2)+3/m
    guardedHostMean T good (fun G => if b≤rootedExtCount A S G then 1 else 0) n 0 g≤
      Real.exp ((j*r:ℕ)*e)*(B/b)^j := by
  classical
  let m := m₀-3*(n:ℝ)
  let p := m/m₀
  let r := (bflOuterEdges s y).card
  let h := (bflOuterFree s.last y).card
  let A := bflTypedPinRoster s y N rho ed u
  let S := bflOuterTestEdges s y (N:=N)
  let F := bflTypedOuterEdges s y
  let R := bflTypedRoots s y
  let L : ℕ := 2+j*(s.last+1)
  let B := (2:ℝ)^h*(L:ℝ)^h*((N:ℝ)^h*p^r/a)
  have h0 : LadderGood emptyLadder := by simp [LadderGood,emptyLadder]
  have hs := (ladderRun_good_count _ _ _ h0 ht).1
  have hn : 0<N := u.1.isLt.pos
  have hp₀ : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0<p := div_pos hm hp₀
  have hp' : p≤1 := (div_le_one hp₀).mpr (by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) n])
  have ha₀ : 0<a := by linarith
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hF : F.card=r := by
    have HE := congrArg Finset.card (bflTypedOuterEdges_map s hs y)
    rw [Finset.card_map] at HE
    exact HE
  have hR : (Finset.univ \ R).card=h := by
    have HE := congrArg Finset.card (bflTypedFree_map s y)
    rw [Finset.card_map] at HE
    exact HE
  have hEmb (f) (hf : f∈A) : Function.Injective f :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.1
  refine guarded_pin_tail_of_attachment A S (fun f => Finset.univ.image f) (Finset.range N)
    {u.1,u.2} T good g m₀ δ K B b n j (s.last+1) r L hm hδ hK hB₀ hb hg
    ?_ ?_ ?_ (bflHostSeenValid u) ?_ ?_ ?_
  · intro f hf
    have hcard := bflTestEdges_card (bflOuterState s y) f (bflOuterState_good s hs y) (hEmb f hf)
    refine ⟨hcard.le,?_⟩
    intro e heS
    change e∈bflOuterTestEdges s y f at heS
    rw [←bflTypedImage_outer_eq s hs y N f] at heS
    obtain ⟨e₀,he₀,rfl⟩ := Finset.mem_image.mp heS
    have hedge := (hs.2.1 (bflEdgePairEmbedding s e₀) (Finset.mem_filter.mp
      (show bflEdgePairEmbedding s e₀∈bflOuterEdges s y from (Finset.mem_filter.mp he₀).2)).1).1
    have Hne : (f e₀.1).val≠(f e₀.2).val := by
      intro H
      have He := congrArg Fin.val (hEmb f hf (Fin.ext H))
      change e₀.1.val<e₀.2.val at hedge
      omega
    dsimp [bflTypedImage,canonicalEdge]
    rcases lt_or_gt_of_ne Hne with h|h
    · simp [min_eq_left h.le,max_eq_right h.le,h,(f e₀.1).isLt,(f e₀.2).isLt]
    · simp [min_eq_right h.le,max_eq_left h.le,h,(f e₀.1).isLt,(f e₀.2).isLt]
  · intro f _
    exact Finset.card_image_le.trans (by simp)
  · dsimp [L]
    exact Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _
  · exact ⟨Finset.Subset.rfl,by simp⟩
  · intro U W f hv _
    exact bflHostSeen_valid_extend s hs y N u U W f hv
  · intro U W hv hU
    have H := weighted_balanced_pin_attachments R U F W (fun f => rho f.val) A bflTypedImage
      L (by dsimp [L]; omega) hU p a hp hp' ha (by simpa using hn)
      (by intro f hf v hv
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2.2 v.val v.isLt
            ((Finset.mem_filter.mp hv).2))
      (fun f hf => bflTypedImage_injective_edges s hs y N f (hEmb f hf))
      (fun f _ e _ he => bflHostSeen_endpoints u U W hv (f e.1) (f e.2) he)
      (fun f hf => bflTypedPin_mask_nonempty s y N rho ed he u f hf U W hv)
      (fun D hD => bflTypedOuter_balanced M hM w s ht hB hmax y hy hye D hD)
      (by rw [hR,hF,Fintype.card_fin]; exact hscale)
    dsimp only at H
    rw [hR,hF,Fintype.card_fin] at H
    simpa only [S,F,bflTypedImage_outer_eq s hs y N] using H

end JSP960.RemovalTerminalLaw
