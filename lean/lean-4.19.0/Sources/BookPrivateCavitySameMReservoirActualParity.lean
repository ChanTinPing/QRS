module

public import BookPrivateCavitySameMReservoirFixedParityKernel
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

theorem actual_cropped_kernel_ready (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (Base X Y : RowState V) (p : Finset V) (d : ℕ)
    (hG : PhysicalSharpInput A sym b) (hSmall : fixedCropSmall (Fintype.card V))
    (hd : (d:ℝ)≤Real.sqrt (Fintype.card V))
    (ha₁ : Base.1.card≤d) (ha₂ : Base.2.card≤d)
    (hx₁ : X.1.card≤d) (hx₂ : X.2.card≤d) (hy₁ : Y.1.card≤d) (hy₂ : Y.2.card≤d)
    (hMlo : (35/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(allFullHost A sym).card)
    (hMhi : ((allFullHost A sym).card:ℝ)≤(36/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ))
    (hZ : (3/10:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites A).card)
    (hp : p.card%2=0) (hYp : Y.1.card%2=Y.2.card%2)
    (hTri : ∀x y z,A x y=true → A x z=true → A y z=true → False) :
    let n := (Fintype.card V:ℝ)
    let L := physicalReservoir A sym b
    let H := rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2
    let F := fullExposedEdges A sym b
    let C := privateEdges F
    let T := restrictConstraints (reservoirTriangles physicalTriangleSites F L) C H
    let M := F.card+reservoirResidual A sym b+Base.1.card+Base.2.card
    let t := outsideBudget M Y-F.card
    let Δ := 3*fixedMaskK n
    FixedParityKernel H T C t (rowResidualTarget F p Y) ∧
      0<H.card-t*(1+3*Δ) ∧ ((t+1:ℕ):ℝ)/((H.card-t*(1+3*Δ):ℕ):ℝ)≤pinActivityCap n := by
  dsimp only
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  let ε := fixedMaskEpsilon n
  let F := fullExposedEdges A sym b
  let L := physicalReservoir A sym b
  let H := rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2
  let C := privateEdges F
  let T := restrictConstraints (reservoirTriangles physicalTriangleSites F L) C H
  let M := F.card+reservoirResidual A sym b+Base.1.card+Base.2.card
  let t := outsideBudget M Y-F.card
  let Δ := 3*fixedMaskK n
  obtain ⟨hn10,hε,hsmall1,hsmall2,hsmall3,_,hsmall6,hsmall7⟩ := hSmall
  have hn : 0<n := by change (10:ℝ)≤n at hn10; linarith
  have hq : 0<q := Real.rpow_pos_of_pos hn _
  have hε0 : 0≤ε := Real.rpow_nonneg hn.le _
  have hd2 : (4:ℝ)*(d:ℝ)^2≤4*n := by
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤d) hd 2
    rw [Real.sq_sqrt hn.le] at hh
    linarith
  have hg1 : 4*(d:ℝ)≤q*n/40 := (mul_le_mul_of_nonneg_left hd (by norm_num)).trans hsmall1
  have hg2 : 4*(d:ℝ)^2≤q^2*n^2/320 := hd2.trans hsmall2
  have hg3 : (29/100:ℝ)*q*n^2+4*(d:ℝ)^2 ≤ (1-ε)*q*(freeFullSites A).card := by
    have hL1 := hd2.trans hsmall3
    have hL2 := mul_le_mul_of_nonneg_left hZ (show 0≤(1-ε)*q by
      exact mul_nonneg (sub_nonneg.mpr (hε.trans (by norm_num))) hq.le)
    have hL3 := mul_le_mul_of_nonneg_right (show (99/100:ℝ)≤1-ε by linarith)
      (show 0≤q*((3/10:ℝ)*n^2) by positivity)
    nlinarith only [hL1,hL2,hL3,show 0≤q*n^2 by positivity]
  obtain ⟨hE,hAdm,hS,hCross,hNon,hVol⟩ := physical_crop_ready A sym b X Y d hG hx₁ hx₂ hy₁ hy₂ hg1 hg2 hg3
  have hRcap : (L.card:ℝ)≤2*q*n^2 := by
    have hRU := hG.ordinary.mass_hi
    have h := mul_le_mul_of_nonneg_right (show 1+ε≤2 by linarith) (show 0≤q*n^2 by positivity)
    exact hRU.trans (by nlinarith only [h])
  have hHL : H⊆L := (Finset.inter_subset_left : H⊆rowReservoir L X.1 X.2).trans (rowReservoir_subset L X.1 X.2)
  have hHc : (H.card:ℝ)≤L.card := by exact_mod_cast Finset.card_le_card hHL
  have hHS (e : Sym2 V) (he : e∈L) : e∈allOffDiagonal := by
    have hMark := (Finset.mem_filter.mp he).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hMark).2.1⟩
  have hSq : (H.card:ℝ)≤n^2 :=
    hHc.trans ((show (L.card:ℝ)≤(allOffDiagonal : Finset (Sym2 V)).card by exact_mod_cast Finset.card_le_card hHS).trans
      card_AllOffDiagonal_le_square)
  have Fno (e : Sym2 V) (he : e∈F) : ¬e.IsDiag := by
    have he' := (Finset.mem_filter.mp he).2.1
    have hr : Sym2.mk (physicalU e) (physicalV e)=e := physicalEndpoints_spec e
    intro h
    rw [←hr,Sym2.mk_isDiag_iff] at h
    rw [←hr] at he'
    change A (physicalU e) (physicalV e)=true at he'
    rw [h] at he'
    exact hTri _ _ _ he' he' he'
  have hEven := shifted_row_residue_even F p Y.1 Y.2 hp hYp Fno
  have ht₆ : 2*(d:ℝ)+1≤q*n^(3/2:ℝ)/200 := by linarith only [hsmall6,hd]
  have htW := numerical_row_budget_window (reservoirResidual A sym b) F.card Base.1.card Base.2.card
    Y.1.card Y.2.card d q ε (allFullHost A sym).card (n^(3/2:ℝ)) hq hε (by positivity)
    hMlo hMhi ⟨hG.ordinary.residual_lo,hG.ordinary.residual_hi⟩ ha₁ ha₂ hy₁ hy₂ ht₆
  change (33/100:ℝ)*q*n^(3/2:ℝ)≤(t:ℝ) ∧ ((t+1:ℕ):ℝ)≤(37/100:ℝ)*q*n^(3/2:ℝ) at htW
  have htUpper : (t:ℝ)≤(37/100:ℝ)*q*n^(3/2:ℝ) := by
    have h := htW.2
    push_cast at h
    linarith
  have hCost : ((t*(1+3*Δ):ℕ):ℝ)≤(1/1000:ℝ)*q*n^2 := by
    have h := mul_le_mul_of_nonneg_right htUpper (show 0≤1+9*(fixedMaskK n:ℝ) by positivity)
    have h' := h.trans hsmall7
    dsimp [Δ]
    push_cast
    nlinarith only [h']
  have hSqrt_pow3 : (Real.sqrt n)^3=n^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hn.le]; norm_num
  have hSqrt_pow4 : (Real.sqrt n)^4=n^2 := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hn.le]; norm_num [Real.rpow_two]
  have hr := physical_pin_ratio_threshold H.card Δ t q (Real.sqrt n) hq (Real.sqrt_pos.2 hn)
    (by rw [hSqrt_pow4]; exact hVol) (by rw [hSqrt_pow3]; exact htW.2) (by rw [hSqrt_pow4]; exact hCost)
  refine ⟨⟨?_,hE,hEven,hAdm,hS,hCross,hNon,hVol,hRcap.trans' hHc,hSq,htW.1,htUpper⟩,hr⟩
  exact_mod_cast hn10

structure StaticExteriorInput (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (Base : RowState V) (p : Finset V) (d : ℕ) : Prop where
  mask : PhysicalSharpInput A sym b
  small : fixedCropSmall (Fintype.card V)
  cap : (d:ℝ)≤Real.sqrt (Fintype.card V)
  base₁ : Base.1.card≤d
  base₂ : Base.2.card≤d
  totalLow : (35/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)≤(allFullHost A sym).card
  totalHigh : ((allFullHost A sym).card:ℝ)≤(36/100:ℝ)*(Fintype.card V:ℝ)^(3/2:ℝ)
  zero : (3/10:ℝ)*(Fintype.card V:ℝ)^2≤(freeFullSites A).card
  pEven : p.card%2=0
  triangle : ∀x y z,A x y=true → A x z=true → A y z=true → False

def rowPairEligible (d : ℕ) (X Y : RowState V) : Prop :=
  X.1.card≤d ∧ X.2.card≤d ∧ Y.1.card≤d ∧ Y.2.card≤d ∧ Y.1.card%2=Y.2.card%2

noncomputable def exactOutsideFullBudget (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (Base : RowState V) : ℕ :=
  (fullExposedEdges A sym b).card+reservoirResidual A sym b+Base.1.card+Base.2.card

noncomputable def actualCrop (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (X Y : RowState V) : Finset (Sym2 V) :=
  rowReservoir (physicalReservoir A sym b) X.1 X.2 ∩ rowReservoir (physicalReservoir A sym b) Y.1 Y.2

noncomputable def actualCropRules (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (X Y : RowState V) : Finset (Finset (Sym2 V)) :=
  let F := fullExposedEdges A sym b
  restrictConstraints (reservoirTriangles physicalTriangleSites F (physicalReservoir A sym b))
    (privateEdges F) (actualCrop A sym b X Y)

noncomputable def actualCropT (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (Base Y : RowState V) : ℕ :=
  outsideBudget (exactOutsideFullBudget A sym b Base) Y-(fullExposedEdges A sym b).card

noncomputable def actualCropParityBounds (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (Base X Y : RowState V) (p : Finset V) : Prop :=
  let F := fullExposedEdges A sym b
  let H := actualCrop A sym b X Y
  let R := actualCropRules A sym b X Y
  let t := actualCropT A sym b Base Y
  let q := rowResidualTarget F p Y
  let c := (3/2:ℝ)/(Fintype.card (V→Bool))
  let T := ((exactRoster H R (privateEdges F) t).card:ℝ)
  let P := ((exactParityRoster H R (privateEdges F) t outsideEndpoints q).card:ℝ)
  c*T≤P ∧ P≤2*c*T

theorem eventual_selection_uniform {X : ℕ→Type*} (good P : ∀ n,X n→Prop)
    (default : ∀ n,X n) (hD : ∀ n,good n (default n))
    (hF : ∀ f : ∀ n,X n,(∀ n,good n (f n))→∀ᶠ n in atTop,P n (f n)) :
    ∀ᶠ n in atTop,∀ x,good n x→P n x := by
  let bad (n : ℕ) := ∃x,good n x ∧ ¬P n x
  let f (n : ℕ) := if h : bad n then Classical.choose h else default n
  have hGood (n : ℕ) : good n (f n) := by
    by_cases h : bad n
    · dsimp only [f]
      rw [dite_eq_left h]
      exact (Classical.choose_spec h).1
    · dsimp only [f]
      rw [dite_eq_right h]
      exact hD n
  filter_upwards [hF f hGood] with n hp
  intro x hx
  exact Classical.byContradiction (fun hn => by
    have hBad : bad n := ⟨x,hx,hn⟩
    dsimp only [f] at hp
    rw [dite_eq_left hBad] at hp
    exact (Classical.choose_spec hBad).2 hp)

set_option maxHeartbeats 1200000 in
theorem actual_cropped_parity_uniform
    {V : ℕ→Type*} [∀n,Fintype (V n)] [∀n,DecidableEq (V n)] [∀n,Fintype (Sym2 (V n))]
    (A : ∀n,V n→V n→Bool) (sym : ∀n x y,A n x y=A n y x) (b : ∀n,Sym2 (V n)→Bool)
    (Base : ∀n,RowState (V n)) (p : ∀n,Finset (V n)) (d : ℕ→ℕ)
    (hInf : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (hReady : ∀ᶠ n in atTop,StaticExteriorInput (A n) (sym n) (b n) (Base n) (p n) (d n)) :
    ∀ᶠ n in atTop,∀ X Y : RowState (V n),rowPairEligible (d n) X Y→
      actualCropParityBounds (A n) (sym n) (b n) (Base n) X Y (p n) := by
  let good (n : ℕ) (x : RowState (V n) × RowState (V n)) := rowPairEligible (d n) x.1 x.2
  let P (n : ℕ) (x : RowState (V n) × RowState (V n)) :=
    actualCropParityBounds (A n) (sym n) (b n) (Base n) x.1 x.2 (p n)
  have hDefault (n : ℕ) : good n ((∅,∅),(∅,∅)) := by simp [good,rowPairEligible]
  have hF (f : ∀ n,RowState (V n) × RowState (V n)) (hGood : ∀ n,good n (f n)) :
      ∀ᶠ n in atTop,P n (f n) := by
    have hKernel := fixed_parity_kernel_eventual
      (fun n => actualCrop (A n) (sym n) (b n) (f n).1 (f n).2)
      (fun n => actualCropRules (A n) (sym n) (b n) (f n).1 (f n).2)
      (fun n => privateEdges (fullExposedEdges (A n) (sym n) (b n)))
      (fun n => actualCropT (A n) (sym n) (b n) (Base n) (f n).2)
      (fun n => rowResidualTarget (fullExposedEdges (A n) (sym n) (b n)) (p n) (f n).2)
      hInf (by
        filter_upwards [hReady] with n h
        obtain ⟨hX₁,hX₂,hY₁,hY₂,hYp⟩ := hGood n
        exact (actual_cropped_kernel_ready (A n) (sym n) (b n) (Base n) (f n).1 (f n).2
          (p n) (d n) h.mask h.small h.cap h.base₁ h.base₂ hX₁ hX₂ hY₁ hY₂
          h.totalLow h.totalHigh h.zero h.pEven hYp h.triangle).1)
    exact hKernel
  filter_upwards [eventual_selection_uniform good P (fun _=>((∅,∅),(∅,∅))) hDefault hF] with n h
  exact fun X Y hxy => h (X,Y) hxy

end JSP960.BookPrivateCavity.SameM.Reservoir

