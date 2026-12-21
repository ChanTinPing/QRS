module

public import RemovalTerminalLawEarlyTrackingBFLMomentTimeline
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def bflHostEdgeRoster (N : ℕ) : Finset Edge :=
  (Finset.range N ×ˢ Finset.range N).filter fun e => e.1≤e.2

set_option maxHeartbeats 900000 in
theorem bflOuter_pin_uniform_real
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter)
    (l : LadderState) (ht : ladderRun emptyLadder w=some l) (hB : BFLBoundedWord M w)
    (hmax : bflOuterMaximal M w) (y : ℕ) (hy : (y,l.last)∈l.edges)
    (hye : w[y-1]?≠some .escape) (N : ℕ) (rho : ℕ→Fin N)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (s : TrackingState)
    (m₀ δ K A Emax : ℝ) (n j : ℕ) (hs : s.index=0) (hN : 0<N)
    (hm : 0<m₀-3*(n:ℝ)) (hδ : 0≤δ) (hK : 0<K)
    (hA : 1≤A) (hA' : (A^2)^(3*M)≤(N:ℝ))
    (hcut : ∀ i ≤ n,1≤(N:ℝ)^(M-2)*((m₀-3*(i:ℝ))/m₀)^(2*M))
    (hEmax : ∀ i ≤ n,
      2*δ*(Real.log m₀-Real.log (m₀-3*(i:ℝ)))+
        (j*(bflOuterEdges l y).card:ℕ)/(K*(m₀-3*(i:ℝ))^2)+3/(m₀-3*(i:ℝ))≤Emax)
    (hg : ∀ i G,good i G → G.Nodup ∧
      (G.toFinset.card:ℝ)=m₀-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧ (∀ e∈G,e.1<e.2) ∧
      (∀ e∈G,(1-δ)*(K*(m₀-3*(i:ℝ))^2)≤((trackingWedges T G e).card:ℝ) ∧
         ((trackingWedges T G e).card:ℝ)≤(1+δ)*(K*(m₀-3*(i:ℝ))^2))) :
    let r := (bflOuterEdges l y).card
    let h := (bflOuterFree l.last y).card
    let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
    let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
    let cap (i : ℕ) := C*((N:ℝ)^h*(p i)^r)/A
    let pins := bflOuterEdges l y ×ˢ bflHostEdgeRoster N
    trackingHit T ∅ (fun z => ¬good z.index z.graph)
      (fun z => ∃ ix∈Finset.range (n+1) ×ˢ pins,
        z.index=ix.1 ∧ good z.index z.graph ∧
        cap ix.1≤((bflOuterPinnedCopies l y N rho z.graph ix.2.1 ix.2.2).card:ℝ)) n s≤
      (n+1:ℝ)*(pins.card:ℝ)*Real.exp ((j*r:ℕ)*Emax)*(1/A)^j := by
  let r := (bflOuterEdges l y).card
  let h := (bflOuterFree l.last y).card
  let C := (2:ℝ)^h*(2+j*(l.last+1):ℕ)^h
  let p (i : ℕ) := (m₀-3*(i:ℝ))/m₀
  let cap (i : ℕ) := C*((N:ℝ)^h*(p i)^r)/A
  let pins := bflOuterEdges l y ×ˢ bflHostEdgeRoster N
  have hA₀ : 0<A := by linarith
  have hA₂ : 1≤A^2 := one_le_pow₀ hA
  have hC : 0<C := by dsimp [C]; positivity
  have hN₀ : 0<(N:ℝ) := by exact_mod_cast hN
  have hNpos : 0<m₀ := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have heq : (n+1:ℝ)*(pins.card:ℝ)*Real.exp ((j*r:ℕ)*Emax)*(1/A)^j =
      (n+1:ℝ)*(pins.card:ℝ)*(Real.exp ((j*r:ℕ)*Emax)*(1/A)^j) := by ring
  dsimp only
  rw [heq]
  apply guardedHostMean_union_time_pin T good
    (fun i pin G => cap i≤((bflOuterPinnedCopies l y N rho G pin.1 pin.2).card:ℝ)) pins n s hs
    (Real.exp ((j*r:ℕ)*Emax)*(1/A)^j)
  intro i hi pin hpin
  obtain ⟨he,hhost⟩ := Finset.mem_product.mp hpin
  obtain ⟨hpIdx,hc⟩ := Finset.mem_filter.mp hhost
  have htarget : pin.2.1≤pin.2.2 ∧ pin.2.2<N :=
    ⟨hc,Finset.mem_range.mp (Finset.mem_product.mp hpIdx).2⟩
  have hm' : 0<m₀-3*(i:ℝ) := by
    have HH : (i:ℝ)≤n := by exact_mod_cast hi
    linarith
  have hp : 0<p i := div_pos hm' hNpos
  have hb : 0<cap i := by dsimp [cap]; positivity
  have H := bflOuter_pin_tail_at_cutoff M hM w l ht hB hmax y hy hye N rho pin.1 pin.2 he htarget
    T s.graph good m₀ δ K (A^2) (cap i) i j hm' hδ hK hA₂ hA' hb (hcut i hi) hg
  apply H.trans
  have hS : ((N:ℝ)^h*(p i)^r)>0 := by positivity
  have heq : C*((N:ℝ)^h*(p i)^r/(A^2))/cap i=1/A := by
    dsimp only [cap]
    field_simp [hC.ne',hS.ne',hA₀.ne']

  change Real.exp ((j*r:ℕ)*_)*(C*((N:ℝ)^h*(p i)^r/(A^2))/cap i)^j≤_
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (one_div_nonneg.mpr hA₀.le) _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hEmax i hi) (Nat.cast_nonneg _))

end JSP960.RemovalTerminalLaw
