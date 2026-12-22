module

public import CriticalQueryActualSpectralNoise
@[expose] public section

/-! Assembled signed rates for one actual fixed-size path. The long
history is a quadratic mean bill whereas short rank windows are a
linear surplus bill; the same physical chart supplies both. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

theorem actual_smooth_moments_from_martingales
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (hr : r≤(univ : Finset V).card) (K W J B M s : ℕ)
    (hKr : K≤r) (hWJ : W≤(J+1)*B) (hB : 0<B) (hM : 1≤M)
    (S : Finset V) (tr : Path (Arrival (V:=V)) K)
    (hJ : 0<(jointSampleCanonical G univ r hr K).mass (S,tr))
    (C : TrueChronology G univ S K) (hSize : S.card=r)
    (x0 : V) (D H Q Cmax δ η u ξ ω b0 bOld bBin v l F energy : ℝ)
    (φ : V→ℝ) (hD : 0≤D) (hH : 0<H) (hQ : 0≤Q) (hC : 0≤Cmax)
    (hδ : 0≤δ) (hδ1 : δ≤1) (hη : 0≤η) (hη1 : η≤1/2) (hω : 0≤ω)
    (hOld : 0≤bOld) (hBin : 0≤bBin) (h0 : 0≤b0) (hF0 : 0≤F) (hv : 0<v)
    (hφ0 : 0<hostDot φ φ) (hNear : ∀ x,|φ x-1|≤η)
    (hDiag : ∀ x,|degreeReal G x-D|≤δ*D)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤Cmax)
    (hF : ∀ y x,|codegreeResidual G φ y x|≤b0)
    (hφ : ∀ x,hostStep G u φ x=ξ*φ x)
    (hcontract : ∀ f,hostDot f φ=0 → euclid (hostStep G u f)≤ω*euclid f)
    (hOldField : ∀ y x,|finitePotential G u (codegreeResidual G φ y) s x|≤bOld)
    (hBinField : ∀ y j, j<s+1 → ∀ x,|(hostStep G u)^[j] (codegreeResidual G φ y) x|≤bBin)
    (hWidth : ∀ i≤K,(active (C.state i).queue).length≤W)
    (hRoots : ∀ i≤K,(C.state i).roots.card≤W)
    (hSample : ∀ x,(hostHits G x S).card≤M)
    (hEnergy : (∑ x∈(C.state K).processed,(degreeReal G x-D)^2)≤energy) :
    let T := initCanonical (univ : Finset V) r hr
    let N := (Fintype.card V:ℝ)
    let p := D/N
    let c := D^2/N
    let μ := (24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/N
    let EK := intervalThreshold bOld v K l
    let EW := intervalThreshold bBin v W l
    let oldX := 2*(W:ℝ)*bOld+EK+(K:ℝ)*(F*bOld+ω^s*(√N*b0)+μ)
    let late := 8*((s+1)*(EW+(W:ℝ)*(F*bBin)+(M:ℝ)*bBin)+(W:ℝ)*(ω^(s+1)*(√N*bBin)))*
      (((W+B-1)/B:ℕ):ℝ)+μ*W
    let xs := 5*(Q^2*energy+(K:ℝ)*((Q*oldX)^2+(Q*(M:ℝ))^2+
      (((r:ℝ)*D/N)*(((K:ℝ)^2*Cmax/2+W+(K:ℝ)*(δ*D))/H))^2))
    let ys := (K:ℝ)*late+(W:ℝ)*(shallowBudget M (s+1):ℝ)*((W:ℝ)*(Cmax+c))
    (∀ i : Fin K,
      C.state i.val=(truePathCursor G T K tr i.val).state ∧
      (truePathCursor G T K tr i.val).quota=(S∩(truePathCursor G T K tr i.val).state.unseen).card ∧
      (pathReadAt K [] tr i).2=fifoArrival (C.obs i.val)) →
    (∀ i : Fin K,H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ)) →
    (∀ i : Fin K,cursorQ (truePathCursor G T K tr i.val)≤Q) →
    (∀ i : Fin K,BatchScoreCap G v (canonicalSchedule G T (pathReadAt K [] tr i).1)) →
    (∀ b : ℝ, 0≤b → ∀ i : Fin K,signedCursorDrift G (truePathCursor G T K tr i.val) u b≤F*b) →
    trueOldNoiseOK G T K s u bOld v l φ tr →
    trueBinNoiseOK G T K W s u bBin v l φ tr →
    ((∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))-
      5*(∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)) ≤ xs) ∧
    (∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))≤ys := by
  classical
  dsimp only
  intro hAlign hPop hQuota hGood hDrift hNoiseK hNoiseW
  let T := initCanonical (univ : Finset V) r hr
  let N : ℝ := Fintype.card V
  let p := D/N
  let c := D^2/N
  let μ := (24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/N
  let EK := intervalThreshold bOld v K l
  let EW := intervalThreshold bBin v W l
  let oldX := 2*(W:ℝ)*bOld+EK+(K:ℝ)*(F*bOld+ω^s*(√N*b0)+μ)
  let late := 8*((s+1)*(EW+(W:ℝ)*(F*bBin)+(M:ℝ)*bBin)+(W:ℝ)*(ω^(s+1)*(√N*bBin)))*
      (((W+B-1)/B:ℕ):ℝ)+μ*W
  let good := fun h=>BatchScoreCap G v (canonicalSchedule G T h)
  have hN : 0<Fintype.card V := Fintype.card_pos
  have hμ : 0≤μ := by dsimp [μ,N]; positivity
  have hEW : 0≤EW := by unfold EW intervalThreshold; positivity
  have hPos : 0<(canonicalPathLaw G T K []).mass tr := by
    rw [true_sample_canonical_path_marginal G univ r hr K hKr]
    let P := jointSampleCanonical G (univ : Finset V) r hr K
    change 0 < ∑ a,if a.2=tr then P.mass a else 0
    apply hJ.trans_le
    have hh := single_le_sum (f:=fun a=>if a.2=tr then P.mass a else 0)
      (fun a _=>by
        change 0≤(if a.2=tr then P.mass a else 0)
        by_cases h : a.2=tr <;> simp [h,P.nonneg])
      (mem_univ (S,tr))
    rw [ite_eq_left rfl] at hh
    exact hh
  have hOldX (i : ℕ) (hi : i∈C.popIndices) :
      |(ordinaryRawCode C x0 i:ℝ)-c*((C.state i).processed.card:ℝ)|≤oldX := by
    have hiK := mem_range.mp (mem_filter.mp hi).1
    have hr0 := actual_processed_column_full_window G C T tr hPos x0 (fun j=>(hAlign j).1)
      (fun j=>(hAlign j).2.2) good hGood u ξ ω φ hφ0 hω hφ hcontract D δ η hD hδ hδ1 hη hη1
      hDiag hNear s i W W hi (hWidth i hiK.le) (hRoots i hiK.le) bOld b0 (F*bOld) EK h0
      (by positivity) hF hOldField (hDrift bOld hOld) (fun y=>hNoiseK y i hiK.le)
    apply hr0.trans
    have he : (i:ℝ)≤K := Nat.cast_le.mpr hiK.le
    have hpc : ((C.state i).processed.card:ℝ)≤K := Nat.cast_le.mpr ((C.processed_card i hiK.le).trans hiK.le)
    have ha := mul_le_mul_of_nonneg_right he (show 0≤F*bOld by positivity)
    have hb := mul_le_mul_of_nonneg_right he (show 0≤ω^s*(√N*b0) by positivity)
    have hc := mul_le_mul_of_nonneg_left hpc hμ
    dsimp only [oldX,μ,N] at *
    linarith only [ha,hb,hc]
  constructor
  · have hMean := actual_smooth_mean_from_processed_energy G C T tr hSize x0 D H Q Cmax W M (δ*D) oldX
      hN hD hH hQ hC (Nat.cast_nonneg _) (by positivity) hCode hDiag
      (fun i=>⟨(hAlign i).1,(hAlign i).2.1⟩) (fun i=>Nat.cast_le.mpr (hRoots i i.isLt.le))
      hPop hQuota (fun x=>Nat.cast_le.mpr (hSample x)) hOldX
    exact hMean.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg Q)) _) (by norm_num))
  · have hLate : 0≤late := by dsimp only [late]; positivity
    have hc0 : 0≤c := by dsimp [c,N]; positivity
    apply actual_rank_slot_sum_from_deep_bound G C (subset_univ _) T tr J B W M (s+1)
      hB hWJ hM hWidth (fun i=>(hAlign i).1) (fun x _=>hSample x) Cmax c late W hC hc0 hLate hCode
      (Nat.cast_le.mpr (hRoots K (le_refl K)))
    intro i hi
    exact actual_true_deep_slot_error G univ r hr K hKr S tr hJ hPos C (fun j=>(hAlign j).1)
      W J B M s hWJ hB hWidth (fun x _=>hSample x) good hGood u ξ ω φ hφ0 hω hφ hcontract bBin
      (F*bBin) EW D δ η hBin (by positivity) hEW hD hδ hδ1 hη hη1 hDiag hNear
      hBinField (hDrift bBin hBin) (fun y j hj off len hl hK=>hNoiseW y j off len hj hl hK) i hi

#print axioms actual_smooth_moments_from_martingales
end
end JSP960.CriticalQuery.Predictable
