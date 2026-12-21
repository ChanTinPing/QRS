module

public import CriticalQueryTrueOldSignedDrive
@[expose] public section

/-! Pack the processed-column martingale, live boundary, restart
charges and host spectral residual into one explicit actual bound. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO Predictable TrueChronology
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] in
theorem actual_root_injection_is_root_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    {P S : Finset V} {K : ℕ} (C : TrueChronology G P S K) (p : ℝ) (f : V→ℝ)
    (s n : ℕ) (hn : n≤K) :
    (∑ i∈range n,C.tallyRootInjection p f s i)=
      ∑ x∈(C.state n).roots,finitePotential G p f s x := by
  have hOne (i : ℕ) (hi : i<K) :
      (∑ x∈(C.state (i+1)).roots,finitePotential G p f s x)=
      (∑ x∈(C.state i).roots,finitePotential G p f s x)+C.tallyRootInjection p f s i := by
    let g := finitePotential G p f s
    have h := C.transitions i hi
    have hr := C.root_pending i hi.le
    generalize a : C.state i=F at h hr
    generalize b : C.state (i+1)=U at h
    generalize d : C.obs i=z at h
    cases h with
    | pop x old hX born hn hb =>
      have hPop : i∈C.popIndices := by simp [popIndices,hi,a,active,hX]
      simp [b,a,actualPop,tallyRootInjection,hPop]
    | restart x hE hS hD =>
      have hPop : i∉C.popIndices := by simp [popIndices,a,hE]
      have hNew : x∉F.roots := by
        intro hx
        obtain h|h := hr x hx
        · exact hD h
        · rw [hE] at h
          cases h
      simp [a,b,actualRestart,sum_insert hNew,tallyRootInjection,hPop,births,d,observationBirth,add_comm]
  induction n with
  | zero => simp [C.initial,initialState]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega),hOne n (by omega)]

theorem actual_processed_column_full_window
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {K : ℕ}
    (C : TrueChronology G univ S K) (T : CanonicalCursor V) (tr : Path (Arrival (V:=V)) K)
    (hPos : 0<(canonicalPathLaw G T K []).mass tr) (x0 : V)
    (hCursor : ∀ i : Fin K, C.state i.val=(truePathCursor G T K tr i.val).state)
    (hRead : ∀ i : Fin K,(pathReadAt K [] tr i).2=fifoArrival (C.obs i.val))
    (good : List (Arrival (V:=V))→Prop) [DecidablePred good]
    (hGood : ∀ i : Fin K,good (pathReadAt K [] tr i).1)
    (p ξ ω : ℝ) (φ : V→ℝ) (hφnorm : 0<hostDot φ φ) (hω : 0≤ω)
    (hφ : ∀ x,hostStep G p φ x=ξ*φ x)
    (hcontract : ∀ f, hostDot f φ=0 → euclid (hostStep G p f)≤ω*euclid f)
    (D δ η : ℝ) (hD : 0≤D) (hδ : 0≤δ) (hδ1 : δ≤1) (hη : 0≤η) (hη1 : η≤1/2)
    (hDiag : ∀ x,|degreeReal G x-D|≤δ*D) (hPerron : ∀ x,|φ x-1|≤η)
    (s i W J : ℕ) (hi : i∈C.popIndices)
    (hW : (active (C.state i).queue).length≤W) (hJ : (C.state i).roots.card≤J)
    (b b0 d E : ℝ) (hb0 : 0≤b0) (hd : 0≤d)
    (hF : ∀ y x,|codegreeResidual G φ y x|≤b0)
    (hB : ∀ y x,|finitePotential G p (codegreeResidual G φ y) s x|≤b)
    (hDrift : ∀ j : Fin K,signedCursorDrift G (truePathCursor G T K tr j.val) p b≤d)
    (hStat : ∀ y,|intervalScalar (innovationOnPath
      (predictableScore G (finitePotential G p (codegreeResidual G φ y) s) (canonicalSchedule G T) good)
        K [] tr) 0 i|≤E) :
    |(ordinaryRawCode C x0 i:ℝ)-(D^2/(Fintype.card V:ℝ))*((C.state i).processed.card:ℝ)|≤
      (W:ℝ)*b+(E+(i:ℝ)*d)+(i:ℝ)*(ω^s*(√(Fintype.card V:ℝ)*b0))+(J:ℝ)*b+
      ((24*η*(D^2+3*δ*D^2+2*D)+(3*δ*D^2+2*D))/(Fintype.card V:ℝ))*((C.state i).processed.card:ℝ) := by
  obtain hiK := mem_range.mp (mem_filter.mp hi).1
  have hb : 0≤b := (abs_nonneg _).trans (hB x0 x0)
  let R := ω^s*(√(Fintype.card V:ℝ)*b0)
  have hR : 0≤R := by dsimp [R]; positivity
  apply true_actual_nominal_old_column C x0 i hi p φ D δ η hD hδ hδ1 hη hη1 hDiag hPerron s
    (E+(i:ℝ)*d) ((W:ℝ)*b) ((i:ℝ)*R) ((J:ℝ)*b)
  · intro y
    exact actual_full_tally_cost_via_canonical_innovations G C T tr hPos x0 hCursor hRead good
      hGood (codegreeResidual G φ y) p s i hiK.le b d E (hB y) hd hDrift (hStat y)
  · intro y
    have h := weight_abs_le (finitePotential G p (codegreeResidual G φ y) s)
      (active (C.state i).queue) b (fun x _=>hB y x)
    simpa only [queueWeight,C.initial,initialState,active,List.nil_append,weight,List.map_nil,List.sum_nil,
      zero_sub,abs_neg] using h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hb)
  · intro y
    apply (abs_sum_le_sum_abs _ _).trans
    have hS := sum_le_sum (s:=range i) (f:=fun j=>|C.tallyResid x0 p (codegreeResidual G φ y) s j|)
      (g:=fun _=>R) (fun j _=>by
        simp only [tallyResid]
        split
        · exact (centered_iterates_uniform G p ξ ω φ (codegreeResidual G φ y) hω hφ
            (codegreeResidual_orthogonal G φ y hφnorm) hcontract s (C.parent x0 j)).trans
              (mul_le_mul_of_nonneg_left (euclid_le_sqrt_card _ b0 hb0 (hF y)) (pow_nonneg hω s))
        · simpa only [abs_zero] using hR)
    simpa [nsmul_eq_mul] using hS
  · intro y
    rw [actual_root_injection_is_root_sum G C p _ s i hiK.le]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [nsmul_eq_mul] using
      (sum_le_sum (s:=(C.state i).roots) (fun v _=>hB y v)).trans
        (show (∑ _∈(C.state i).roots,b)≤(J:ℝ)*b by
          simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) hb)

#print axioms actual_processed_column_full_window
end
end JSP960.CriticalQuery.FixedSample
