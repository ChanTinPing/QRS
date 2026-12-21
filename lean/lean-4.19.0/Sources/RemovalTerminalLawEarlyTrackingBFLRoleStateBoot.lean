module

public import RemovalTerminalLawEarlyTrackingBFLRoleFamilyHit
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem bflRole_state_strip_bound
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (w : List LadderLetter) (hw : BFLBoundedWord M w) (hne : w≠[])
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    let S := bflPhysicalWordScale N (p z.index) w
    let S₀ := bflPhysicalWordScale N (p z.index) w.dropLast
    let X := bflPhysicalWordCount w a b z.graph - S/S₀*bflPhysicalWordCount w.dropLast a b z.graph
    |X|≤bflSignedWeight M w.length (escapeCount w)*ζ z.index*S := by
  classical
  let S := bflPhysicalWordScale N (p z.index) w
  let S₀ := bflPhysicalWordScale N (p z.index) w.dropLast
  let X := bflPhysicalWordCount w a b z.graph - S/S₀*bflPhysicalWordCount w.dropLast a b z.graph
  let B := bflSignedWeight M w.length (escapeCount w)*ζ z.index*S
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hB : 0<B := by
    have hS : 0<S := bflTemplateScale_pos _ _ hN hp _
    unfold B bflSignedWeight
    positivity
  have hCat (σ : Bool) : (w,(a,b),σ)∈bflStripCatalogue N M := by
    simp [bflStripCatalogue,hab,(mem_bflTrackedWords M hM w).mpr ⟨hw,hne⟩]
  have H := hGood (w,(a,b),true) (hCat true)
  have H' := hGood (w,(a,b),false) (hCat false)
  change 1*X/B<1 at H
  change (-1)*X/B<1 at H'
  rw [one_mul,div_lt_iff₀ hB,one_mul] at H
  rw [neg_one_mul,div_lt_iff₀ hB,one_mul] at H'
  change |X|≤B
  exact abs_le.mpr ⟨by linarith only [H'],H.le⟩

theorem bflRole_word_scale_take_ratio {N : ℕ} (p : ℝ) (w : List LadderLetter)
    (hW : LadderWordAllowed w) (i : ℕ) (hi : i<w.length) :
    bflPhysicalWordScale N p (w.take (i+1)) =
      ((N:ℝ)*p^((w[i]?.getD LadderLetter.escape).edgeCount))*bflPhysicalWordScale N p (w.take i) := by
  have hw := ladderWordAllowed_prefix (w.take i) (w.drop i) (by simpa only [List.take_append_drop] using hW)
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor (w.take i) hw
  have wt := ladderWordAllowed_prefix (w.take (i+1)) (w.drop (i+1))
    (by simpa only [List.take_append_drop] using hW)
  obtain ⟨t,ht⟩ := ladderWordAllowed_constructor (w.take (i+1)) wt
  have hr : ladderStep s w[i]=some t := by
    rw [List.take_succ_eq_append_getElem hi,ladderRun_append,hs] at ht
    cases h : ladderStep s w[i] with
    | none => simp [ladderRun,h] at ht
    | some u => simpa [ladderRun,h] using ht
  have hg := (ladderRun_good_count _ _ _ (by simp [LadderGood,emptyLadder]) hs).1
  unfold bflPhysicalWordScale
  rw [bflWordState_of_actual _ t ht,bflWordState_of_actual _ s hs,List.getElem?_eq_getElem hi]
  exact bflTemplateScale_step N p s t w[i] hg hr

set_option maxHeartbeats 2100000 in
/-- Every actual full ladder count is controlled inside the common
strip stop because its signed prefix errors telescope; it is not an
extra probabilistic hypothesis used in the drift. -/
theorem bflRole_actual_all_counts_from_strips
    {N M : ℕ} (hM : 3≤M) (p ζ : ℕ→ℝ) (z : TrackingState)
    (a b : Fin N) (hab : a≠b) (w : List LadderLetter) (hW : BFLBoundedWord M w)
    (hp : 0<p z.index) (hζ : 0<ζ z.index)
    (hGood : ∀ j∈bflStripCatalogue N M,bflPhysicalStripScore N M p ζ j z<1) :
    |bflPhysicalWordCount w a b z.graph/bflPhysicalWordScale N (p z.index) w-1|≤
       ζ z.index*(w.length:ℝ)*(3:ℝ)^(3*M) := by
  let W i := bflPhysicalWordCount (w.take i) a b z.graph
  let S i := bflPhysicalWordScale N (p z.index) (w.take i)
  let q (i : ℕ) := (N:ℝ)*(p z.index)^((w[i]?.getD LadderLetter.escape).edgeCount)
  let K i := bflSignedWeight M (w.take (i+1)).length (escapeCount (w.take (i+1)))
  have hN : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have hS : ∀ i≤w.length,0<S i := fun i _ => bflTemplateScale_pos _ _ hN hp _
  have hq : ∀ i<w.length,S (i+1)=q i*S i := fun i hi => bflRole_word_scale_take_ratio _ _ hW.1 i hi
  have h0 : W 0=S 0 := by
    change bflPhysicalWordCount [] a b z.graph=bflPhysicalWordScale N (p z.index) []
    simp only [bflPhysicalWordCount,bflPhysicalWordScale,show bflWordState []=emptyLadder by rfl,
      bflTemplateScale_empty,bflRole_empty_count a b hab z.graph,Nat.cast_one]
  have hXi (i : ℕ) (hi : i<w.length) : |W (i+1)-q i*W i|≤K i*ζ z.index*S (i+1) := by
    let v := w.take (i+1)
    have hv : BFLBoundedWord M v := BFLBoundedWord_prefix M hM v (w.drop (i+1))
      (by simpa only [v,List.take_append_drop] using hW)
    have hn : v≠[] := by
      have hh : v.length=i+1 := by unfold v; rw [List.length_take,Nat.min_eq_left (by omega)]
      intro hc
      rw [hc] at hh
      simp at hh
    have hd : v.dropLast=w.take i := by
      unfold v
      rw [List.take_succ_eq_append_getElem hi,List.dropLast_concat]
    have H := bflRole_state_strip_bound hM p ζ z a b hab v hv hn hp hζ hGood
    dsimp only at H
    rw [hd] at H
    change |W (i+1)-S (i+1)/S i*W i|≤K i*ζ z.index*S (i+1) at H
    have hDiv : S (i+1)/S i=q i := by rw [hq i hi]; field_simp [(hS i hi.le).ne']
    rwa [hDiv] at H
  have H := bflRelative_ladder_from_strips w.length W S q K (ζ z.index) hS hq h0 hXi
  have hK (i : ℕ) : K i≤(3:ℝ)^(3*M) := by
    unfold K bflSignedWeight
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hB : (∑ i∈Finset.range w.length,K i)≤(w.length:ℝ)*(3:ℝ)^(3*M) := by
    refine (Finset.sum_le_sum (fun i _ => hK i)).trans_eq ?_
    simp
  have h := H.trans (mul_le_mul_of_nonneg_left hB hζ.le)
  simpa only [W,S,List.take_length,mul_assoc] using h

end JSP960.RemovalTerminalLaw
