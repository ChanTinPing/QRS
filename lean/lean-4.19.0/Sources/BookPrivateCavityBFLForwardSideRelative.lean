module

public import BookPrivateCavityBFLForwardSideProduct
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

private theorem cast_choice_prod (w : List LadderLetter) (d c : ℕ) :
    ((w.map (choiceFactor d c)).prod:ℝ) =
      (w.map (realChoiceFactor d c)).prod := by
  induction w with
  | nil => simp
  | cons l w ih =>
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul,ih]
    cases l <;> rfl

set_option maxHeartbeats 1800000 in
theorem bfl_side_forward_actual_relative {j N : ℕ} (F : ForwardSideFan j)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hw : ladderRun s w=some t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (root : ℕ→Fin N) (g : Graph) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last+w.length+1≤B) (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (p a : ℝ) (hp : 0≤p) (ha : 0≤a) (ha1 : a≤1)
    (hLd : (1-a)*((N:ℝ)*p)≤((dLo-B:ℕ):ℝ))
    (hLc : (1-a)*((N:ℝ)*p^2)≤((cLo-B:ℕ):ℝ))
    (hUd : (dHi:ℝ)≤(1+a)*((N:ℝ)*p))
    (hUc : (cHi:ℝ)≤(1+a)*((N:ℝ)*p^2))
    (hA : let S := (N:ℝ)^(j+1)*p^F.edges.card
          let A := rootedExtCount (sideFullRoster F I root) (sideImageTests F root) g
          (1-a)*S≤A ∧ A≤(1+a)*S) :
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let S := (N:ℝ)^(j+1+w.length)*p^(F.edges.card+(w.map LadderLetter.edgeCount).sum);
    let Y := ((fullSideLadderRoster t ht I root g).card:ℝ);
    (1-a)^(w.length+1)*S≤Y ∧ Y≤(1+a)^(w.length+1)*S := by
  classical
  dsimp only at hA ⊢
  have hCount := bfl_side_forward_actual_product F s t w hs hw I hI h0 h1 hCov hEdges root g
    dLo dHi cLo cHi B hB H
  dsimp only at hCount
  simp only [cast_choice_prod] at hCount
  have hP := real_choice_interval_product w ((N:ℝ)*p) ((N:ℝ)*p^2)
    ((dLo-B:ℕ):ℝ) ((cLo-B:ℕ):ℝ) dHi cHi a ha ha1 (by positivity) (by positivity)
    hLd hLc hUd hUc (by positivity) (by positivity)
  rw [real_choice_density_scale] at hP
  have hnon : 0≤1-a := sub_nonneg.mpr ha1
  have hp0 : 0≤(N:ℝ)^w.length*p^((w.map LadderLetter.edgeCount).sum) := by positivity
  have hL := mul_le_mul hA.1 hP.1 (mul_nonneg (pow_nonneg hnon _) hp0)
    ((mul_nonneg hnon (by positivity)).trans hA.1)
  have hU := mul_le_mul hA.2 hP.2 (by
    rw [← cast_choice_prod]; positivity) (by positivity)
  constructor
  · refine le_trans ?_ (hL.trans hCount.1)
    apply le_of_eq
    simp only [pow_succ (1-a) w.length,pow_add]
    ring
  · refine (hCount.2.trans hU).trans ?_
    apply le_of_eq
    simp only [pow_succ (1+a) w.length,pow_add]
    ring

end JSP960.BookPrivateCavity

