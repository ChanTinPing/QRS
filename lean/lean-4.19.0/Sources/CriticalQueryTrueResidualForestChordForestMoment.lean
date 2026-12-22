module

public import CriticalQueryTrueResidualForestChordForestWitness
public import CriticalQueryTrueResidualForestChordForestLeading
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Finite complete clean-chord binomial-moment estimate underlying
the forest same-host induced/noninduced comparison. The only
probabilistic inputs here are quantitative fixed-host hypotheses. -/
theorem forest_multicomponent_clean_binomial_moment_bound (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (b L m : ℕ) (hc : t.maxWidth≤b)
    (hNonempty : 0<Fintype.card (ForestPosition t))
    (p δ D d : ℝ) (B₁ B₂ : ℕ) (hp : 0<p) (hδ : 0≤δ)
    (hD : 0<D) (hd : 0<d) (hN : 0<(H.card:ℝ))
    (hMin : ∀ x∈H,d≤forestHostDegree H (forestAdjMatrix G) x)
    (hav : ∑ x∈H,forestHostDegree H (forestAdjMatrix G) x=(H.card:ℝ)*D)
    (hdeg : ∀ x∈H,|forestHostDegree H (forestAdjMatrix G) x/D-1|≤1/32)
    (hBranch : ∀ s,s.maxWidth≤b+1 → ∀ x∈H,
      |forestBranchPsi H (forestHostStationary H (forestAdjMatrix G))
        (forestHostTransition H (forestAdjMatrix G)) (forestHostField H (forestAdjMatrix G) D) s x-1|≤1/32)
    (hB₁ : ∀ x∈H,(H.filter (G.Adj x)).card≤B₁)
    (hB₂ : ∀ x∈H,∀ y∈H,x≠y →
      (H.filter (fun z=>G.Adj x z ∧ G.Adj y z)).card≤B₂)
    (ω : ℝ) (hω : 0≤ω) (hω1 : ω≤1) (hω' : 4352*ω≤1)
    (hSmall : 2*(H.card:ℝ)*(4352*ω)^L≤1)
    (hSpec : let A := forestAdjMatrix G
      let π := forestHostStationary H A
      let P := forestHostTransition H A
      ∀ g : X→ℝ,forestL2 H π (forestKernelApply H (fun x y=>P x y-π y) g)≤ω*forestL2 H π g)
    (hRel : let μ := fun i=>forestMarkProb H G t none i
      ∀ i j : ForestPosition t,
        |((∑ y∈H,∑ z∈H,μ i y*μ j z*forestAdjMatrix G y z)/p)-1|≤δ)
    (hWin : let k := (Fintype.card (ForestPosition t):ℝ)
      let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
      k^2*u≤1) :
    let k := (Fintype.card (ForestPosition t):ℝ)
    let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
    let ε := 2*(H.card:ℝ)*(4352*ω)^L
    let E := (m:ℝ)*δ
    let B := ((b+2)^(1+16*m*L):ℕ)
    let ρ := (1+ε)^(8*m)
    let n := ((forestChordPairs t).card.choose m:ℝ)
    let err := p^m*((1+ε)^(4*m)*(1+E+Real.exp E*E^2)-1) +
        (2*m*(b+2):ℕ)*((1+ε)^(4*m)*((2/(H.card:ℝ))*(p*(1+δ))^(m-1)))
    |forestCleanChordMoment H G t m-n*p^m|≤
      n*err + ((2*m:ℕ)^2)*k^(2*m-1)*(B:ℝ)*(p^m+ρ*u^m) +
      ((2*m:ℕ)^(2*m))*ρ*(B:ℝ)^(2*m)*(k*u) := by
  classical
  dsimp only
  let V := ForestPosition t
  let I := Fin m×Bool
  let k := (Fintype.card V:ℝ)
  let u := max ((B₁:ℝ)*(2/(H.card:ℝ))) ((B₂:ℝ)*(5/(3*d)))
  let ε := 2*(H.card:ℝ)*(4352*ω)^L
  let E := (m:ℝ)*δ
  let R := 1+16*m*L
  let B := (b+2)^R
  let ρ := (1+ε)^(8*m)
  let err := p^m*((1+ε)^(4*m)*(1+E+Real.exp E*E^2)-1) +
      ((2*m*(b+2):ℕ):ℝ)*((1+ε)^(4*m)*((2/(H.card:ℝ))*(p*(1+δ))^(m-1)))
  let S := (forestChordPairs t).powersetCard m
  let W := ↥S
  let A := forestTemplateNeighbors t
  let mass := fun (w : W)=>forestCleanJointMass H G t w.val
  let size := fun (w : W)=>(mem_powersetCard.mp w.2).2
  let code := fun w : W=>forestChordWitnessSlots m w.val (size w)
  let good := fun w : W=>∀ i j : I,i≠j → code w j∉forestStepBall A (code w i) R
  let μ := fun i=>forestMarkProb H G t none i
  have hd' : ∀ x∈H,0<forestHostDegree H (forestAdjMatrix G) x := fun x hx=>hd.trans_le (hMin x hx)
  have hne : H.Nonempty := card_pos.mp (by exact_mod_cast hN)
  have hAllow := forest_allowed_nonempty_from_degree H G hd'
  have hA₀ : (forestAllowed H G none).Nonempty := by exact forest_allowed_root_nonempty _ hne
  have hPos := forest_labelings_pos_of_allowed H G hAllow t none hA₀
  have hAll (w : W) := forest_multicomponent_all_witnesses_pattern_upper H G t b L hc w.val
    (mem_powersetCard.mp w.2).1 D d B₁ B₂ hD hd hN hMin hav hdeg hBranch hB₁ hB₂ ω hω hω1 hω' hSmall hSpec
  choose C T word hCharts using hAll
  let key := fun w : W=>forestChartRoot ((C w).cut (forestChartAllLong (C w) (T w) (word w) L) μ)
    (forestPosDepth t)
  let bad := fun w : W=>forestChordPatternDefect w.val (key w)
  let U : Finset W := univ
  have hInj : Set.InjOn code (↑U : Set W) := by
    intro f hf g hg he
    exact Subtype.ext (forest_chord_witness_slots_inj m f.val g.val (size f) (size g) he)
  have hK0 : 0<Fintype.card V := hNonempty
  have hK : 1≤k := by
    unfold k
    exact_mod_cast (Nat.succ_le_of_lt hK0)
  have hB : ∀ v,(forestStepBall A v R).card≤B := by
    intro v
    apply forest_step_ball_card A v (b+1) _ R
    intro y
    change (forestTemplateNeighbors t y).card≤b+1
    rw [forest_template_neighbors_card]
    have hb := (forest_max_width_iff_child_width t b).mp hc |>.2 y
    split <;> omega
  have hB0 : 1≤B := one_le_pow₀ (by omega)
  have hu : 0≤u := (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by norm_num) hN.le)).trans (le_max_left _ _)
  have hε : 0≤ε := mul_nonneg (mul_nonneg (by norm_num) hN.le) (pow_nonneg (mul_nonneg (by norm_num) hω) L)
  have h1ε : 1≤1+ε := le_add_of_nonneg_right hε
  have hρ : 0≤ρ := pow_nonneg (by linarith only [hε]) _
  have hE : 0≤E := mul_nonneg (Nat.cast_nonneg _) hδ
  have hErr : 0≤err := by
    have hQ : 1≤1+E+Real.exp E*E^2 := by nlinarith [mul_nonneg (Real.exp_nonneg E) (sq_nonneg E)]
    have hX : 1≤(1+ε)^(4*m)*(1+E+Real.exp E*E^2) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1ε) hQ
    exact add_nonneg (mul_nonneg (pow_nonneg hp.le _) (sub_nonneg.mpr hX))
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by linarith only [hε]) _)
        (mul_nonneg (div_nonneg (by norm_num) hN.le)
          (pow_nonneg (mul_nonneg hp.le (by linarith only [hδ])) _))))
  have hGood : ∀ w∈U,good w → |mass w-p^m|≤err := by
    intro w _ hw
    obtain ⟨hFar,hSlots⟩:=forest_good_slots_unpack A R m w.val (size w) hw
    have h := forest_multicomponent_hom_leading_clean H G t b L R hc w.val hFar
      (Nat.add_le_add_left (Nat.mul_le_mul_right L (by rw [size w]; omega)) 1)
      hSlots p δ D hp hδ hD hN hd' hav hdeg hBranch ω hω hω1 hω' hSmall hSpec (fun e _=>hRel e.1 e.2)
    simpa only [mass,err,ε,E,size w,Nat.cast_mul,Nat.cast_ofNat] using h
  have hBound : ∀ w : W, mass w≤ρ*u^(forestChordPatternTests w.val (key w)) := by
    intro w
    have hh := (hCharts w).2.2.2.2
    change mass w≤(1+ε)^(8*w.val.card)*u^(forestChordPatternTests w.val (key w)) at hh
    simpa only [ρ,size w] using hh
  have hNear : ∀ w∈U,¬good w → ¬bad w → mass w≤ρ*u^m := by
    intro w _ _ hd
    have hs := forest_chord_pattern_tests_no_defect w.val (key w) hd
    simpa only [hs,size w] using hBound w
  have hMass : ∀ w∈U,0≤mass w := by
    intro w _
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hPart := forest_chord_partitioned_error U mass good bad (p^m) err (ρ*u^m)
    (pow_nonneg hp.le _) hErr (mul_nonneg hρ (pow_nonneg hu _)) hMass hGood hNear
  have hNearCount := forest_near_witness_family_count A R B hB U code hInj
  have hNearMul : (((U.filter (fun w=>¬good w)).card:ℝ)) ≤
      ((Fintype.card I:ℝ)^2)*(k^(Fintype.card I-1)*(B:ℝ)) := by
    dsimp only [good,k]
    exact_mod_cast hNearCount
  let U' := U.filter (fun w=>¬good w ∧ bad w)
  have hPat : ∀ w∈U',∃ r : I→I,∃ s : ℕ,
      (∀ j,code w j∈forestStepBall A (code w (r j)) R) ∧
      ((univ : Finset I).image r).card+1≤2*s ∧ mass w≤ρ*u^s := by
    intro w hw
    obtain ⟨hMark,hSize,hC,hTr,_⟩:=hCharts w
    have hRT : 2*(T w).card*L≤R := by
      have hh : 2*(T w).card≤16*m := by rw [size w] at hSize; omega
      exact (Nat.mul_le_mul_right L hh).trans (by unfold R; omega)
    obtain ⟨r,hCard,hP⟩:=forest_actual_witness_representative H G t w.val m (size w)
      (T w) (C w) (word w) L R μ hC hTr (fun i _ _=>forest_mark_sum_one H G t none i hPos) hMark hRT
    have hd : bad w := (mem_filter.mp hw).2.2
    exact ⟨r,forestChordPatternTests w.val (key w),hP,
      hCard.symm ▸ forest_chord_pattern_deficit w.val (key w) hd,hBound w⟩
  have hBadSum := forest_chord_defective_family_sum A R B hB0 hB U' code
    (hInj.mono (fun w hw=>(mem_filter.mp hw).1)) mass ρ u hρ hu hK hWin hPat
  have hTally : ∑ w∈U,mass w=forestCleanChordMoment H G t m := by
    rw [forest_clean_moment_witness_sum]
    rw [←Finset.sum_attach S (forestCleanJointMass H G t),attach_eq_univ]
  have hUC : U.card=(forestChordPairs t).card.choose m := by
    rw [show U=univ from rfl,card_univ,Fintype.card_coe,card_powersetCard]
  have hIC : Fintype.card I=2*m := by
    simp [I,Fintype.card_prod,Nat.mul_comm]
  rw [hTally,hUC] at hPart
  refine hPart.trans ?_
  rw [hIC] at hNearMul hBadSum
  have hMid := mul_le_mul_of_nonneg_right hNearMul (add_nonneg (pow_nonneg hp.le m) (mul_nonneg hρ (pow_nonneg hu m)))
  have hBad' : (∑ w∈U',mass w)≤ ((2*m:ℕ)^(2*m):ℝ)*ρ*(B:ℝ)^(2*m)*(k*u) := by
    have hFun : Fintype.card (I→I)=(2*m)^(2*m) := by rw [Fintype.card_fun,hIC]
    change (∑ w∈U',mass w) ≤ (Fintype.card (I→I):ℝ)*(ρ*(B:ℝ)^(2*m)*(k*u)) at hBadSum
    rw [hFun] at hBadSum
    simpa only [Nat.cast_pow,mul_assoc] using hBadSum
  have hSum := add_le_add (add_le_add_right hMid
    (((forestChordPairs t).card.choose m:ℝ)*err)) hBad'
  convert hSum using 1 <;> simp only [V,k,B,R,ρ,ε,u,err,E,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  (unfold U'; congr 6)
end
end JSP960.CriticalQuery.FixedSample

