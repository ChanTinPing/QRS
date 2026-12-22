module

public import BookPrivateCavitySameMReservoirPhysicalPivots
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def allOffDiagonal : Finset (Sym2 V) := Finset.univ.filter (fun e=>¬e.IsDiag)

noncomputable def allFullHost (A : V→V→Bool) (sym : ∀x y,A x y=A y x) : Finset (Sym2 V) :=
  (allOffDiagonal : Finset (Sym2 V)).filter (fun e=>fullHostSite A sym e=true)

noncomputable def reservoirResidual (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool) : ℕ :=
  maskCard (allFullHost A sym) b

theorem card_AllOffDiagonal_le_square : ((allOffDiagonal : Finset (Sym2 V)).card:ℝ)≤(Fintype.card V:ℝ)^2 := by
  have h : (allOffDiagonal : Finset (Sym2 V)) ⊆
      (Finset.univ : Finset (V×V)).image (fun p => Sym2.mk p.1 p.2) := by
    intro e _
    exact Finset.mem_image.mpr ⟨physicalEndpoints e,Finset.mem_univ _,physicalEndpoints_spec e⟩
  have hh := (Finset.card_le_card h).trans Finset.card_image_le
  simp only [Finset.card_univ,Fintype.card_prod] at hh
  exact_mod_cast (show (allOffDiagonal : Finset (Sym2 V)).card≤(Fintype.card V)^2 by simpa [pow_two] using hh)

omit [Fintype V] in
theorem physical_masked_eq (b : Sym2 V→Bool) :
    fullMaskedEdges b=(allOffDiagonal : Finset (Sym2 V)).filter (fun e=>b e=true) := by
  ext e
  simp [allOffDiagonal,fullMaskedEdges]

theorem physical_residual_le (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False) :
    reservoirResidual A sym b≤(physicalReservoir A sym b).card := by
  let F := fullExposedEdges A sym b
  let R := fullMaskedEdges b
  let T := (allFullHost A sym).filter (fun e => b e=true)
  have hTR : T⊆R := by
    intro e he
    have hh := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp hh.1).1).2,hh.2⟩
  have hc : Compatible physicalTriangleSites id (F∪T) := by
    intro C hC hSub
    obtain ⟨x,y,z,_,_,_,rfl⟩ := (physicalTriangleSites_mem C).mp hC
    have hFull (e : Sym2 V) (h : e∈F∪T) : fullHostSite A sym e=true := by
      rcases Finset.mem_union.mp h with he|he
      · exact (Finset.mem_filter.mp he).2.1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    exact hTri x y z
      (hFull (Sym2.mk x y) (hSub (by simp [pivotTriangle])))
      (hFull (Sym2.mk x z) (hSub (by simp [pivotTriangle,pivotLegs])))
      (hFull (Sym2.mk y z) (hSub (by simp [pivotTriangle,pivotLegs])))
  exact Finset.card_le_card (completion_occupied_allowed physicalTriangleSites F R T hTR hc)

omit [Fintype (Sym2 V)] in
theorem physical_reservoir_mass_lower (L : Finset (Sym2 V)) (q : ℝ) (hq : 0≤q) (hN : 3≤Fintype.card V)
    (hCross : ∀ S : Finset V, q*Fintype.card V/20*((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤
      ((crossingSet L physicalU physicalV S).card:ℝ)) :
    q*(Fintype.card V:ℝ)^2/60≤L.card := by
  let k := Fintype.card V/2
  have hk : k≤(Finset.univ : Finset V).card := by simp [k]; omega
  obtain ⟨S,_,hS⟩ := Finset.exists_subset_card_eq hk
  have h := hCross S
  rw [hS, min_eq_left (by dsimp [k]; omega)] at h
  have hkc : (Fintype.card V:ℝ)≤3*(k:ℝ) := by
    have hn : Fintype.card V≤3*k := by dsimp [k]; omega
    exact_mod_cast hn
  have hh := mul_nonneg (mul_nonneg hq (show (0:ℝ)≤Fintype.card V by positivity))
    (show (0:ℝ)≤3*(k:ℝ)-Fintype.card V by linarith)
  have hL : ((crossingSet L physicalU physicalV S).card:ℝ)≤L.card := by
    exact_mod_cast Finset.card_le_card (crossingSet_subset L physicalU physicalV S)
  nlinarith

theorem physical_reservoir_mass_upper (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (b : Sym2 V→Bool) (q ε : ℝ) (hq : 0≤q) (hε : 0≤ε)
    (hM : |(maskCard (allOffDiagonal : Finset (Sym2 V)) b:ℝ)-
        q*(allOffDiagonal : Finset (Sym2 V)).card|≤ε*q*(allOffDiagonal : Finset (Sym2 V)).card) :
    ((physicalReservoir A sym b).card:ℝ) ≤ (1+ε)*q*(Fintype.card V:ℝ)^2 := by
  have hsub : physicalReservoir A sym b⊆fullMaskedEdges b := Finset.filter_subset _ _
  have hh : ((physicalReservoir A sym b).card:ℝ)≤(fullMaskedEdges b).card := by exact_mod_cast Finset.card_le_card hsub
  rw [physical_masked_eq] at hh
  change ((physicalReservoir A sym b).card:ℝ)≤maskCard _ _ at hh
  have hm := (abs_le.mp hM).2
  have hz := mul_le_mul_of_nonneg_left (@card_AllOffDiagonal_le_square V _ _ _)
    (mul_nonneg (show 0≤1+ε by linarith) hq)
  nlinarith

variable {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def maskBadMass (q : ℝ) (P : (K→Bool)→Prop) : ℝ :=
  ∑ b : K→Bool, if P b then maskWeight q b else 0

theorem maskBadMass_mono (q : ℝ) (hq : 0≤q) (hq₁ : q≤1)
    (P Q : (K→Bool)→Prop) (h : ∀ b,P b → Q b) :
    maskBadMass q P≤maskBadMass q Q := by
  apply Finset.sum_le_sum
  intro b _

  by_cases hp : P b
  · rw [ite_eq_left hp,ite_eq_left (h b hp)]
  · rw [ite_eq_right hp]
    split
    · exact maskWeight_nonneg q hq hq₁ b
    · rfl

theorem maskBadMass_or (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (P Q : (K→Bool)→Prop) :
    maskBadMass q (fun b => P b ∨ Q b)≤maskBadMass q P+maskBadMass q Q :=
  by
    unfold maskBadMass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => ?_
    have hw := maskWeight_nonneg q hq hq₁ b
    by_cases h1 : P b <;> by_cases h2 : Q b <;> simp [h1,h2,hw]

structure PhysicalMaskChecks (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (q ε : ℝ) (k : ℕ) (b : Sym2 V→Bool) : Prop where
  cuts : ∀ S : Finset V, 0<S.card → S.card≤Fintype.card V/2 → ¬cutMaskBad A q S b
  noncross : ∀ S : Finset V,q^2*(Fintype.card V:ℝ)^2/160≤(availableNoncross A sym S b).card
  pivots : ∀ xy,¬pivotMaskBad A k xy b
  hostCount : |(reservoirResidual A sym b:ℝ)-q*(allFullHost A sym).card|≤ε*(q*(allFullHost A sym).card)
  markCount : |(maskCard (allOffDiagonal : Finset (Sym2 V)) b:ℝ)-
        q*(allOffDiagonal : Finset (Sym2 V)).card|≤ε*(q*(allOffDiagonal : Finset (Sym2 V)).card)

set_option maxHeartbeats 1200000 in
theorem physical_mask_all_checks (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (d q ε : ℝ) (k : ℕ) (hd : 0<d) (hq : 0≤q) (hq₁ : q≤1)
    (hD : ∀x,degreeReal A x≤d) (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hN : 10≤Fintype.card V) (hε : 0<ε) (hε₁ : ε≤2)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (hsmall : (Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80)≤1/2) :
    maskBadMass q (fun b => ¬PhysicalMaskChecks A sym q ε k b) ≤
      2*((Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80)) +
      ((2:ℝ)^(Fintype.card V) * (Real.exp (-(q*(Fintype.card V:ℝ)^2)/(640*d))+
        Real.exp (-(q^2*(Fintype.card V:ℝ)^2)/640)))+
      ((Fintype.card V:ℝ)^2*((Real.exp (4*d*q)+Real.exp (2*(Fintype.card V:ℝ)*q^2))/(2:ℝ)^k))+
      2*Real.exp (-(q*(allFullHost A sym).card)*ε^2/4) +
      2*Real.exp (-(q*(allOffDiagonal : Finset (Sym2 V)).card)*ε^2/4) := by
  let P₁ (b : Sym2 V→Bool) := ∃ S : Finset V, 0<S.card ∧ S.card≤Fintype.card V/2 ∧ cutMaskBad A q S b
  let P₂ (b : Sym2 V→Bool) := ∃ S : Finset V, ((availableNoncross A sym S b).card:ℝ)<q^2*(Fintype.card V:ℝ)^2/160
  let P₃ (b : Sym2 V→Bool) := ∃ xy,pivotMaskBad A k xy b
  let P₄ (b : Sym2 V→Bool) := ε*(q*(allFullHost A sym).card) < |(reservoirResidual A sym b:ℝ)-q*(allFullHost A sym).card|
  let P₅ (b : Sym2 V→Bool) := ε*(q*(allOffDiagonal : Finset (Sym2 V)).card) <
    |(maskCard (allOffDiagonal : Finset (Sym2 V)) b:ℝ)-q*(allOffDiagonal : Finset (Sym2 V)).card|
  have hs := maskBadMass_mono q hq hq₁ (fun b => ¬PhysicalMaskChecks A sym q ε k b)
      (fun b => (((P₁ b∨P₂ b)∨P₃ b)∨P₄ b)∨P₅ b) (by
    intro b hG
    by_contra! h
    apply hG
    rcases h with ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩
    refine ⟨?_,?_,?_,le_of_not_gt h4,le_of_not_gt h5⟩
    · intro S hS hS' hh
      exact h1 ⟨S,hS,hS',hh⟩
    · intro S
      exact le_of_not_gt (fun hh => h2 ⟨S,hh⟩)
    · intro xy hh
      exact h3 ⟨xy,hh⟩)
  have ha₁ : maskBadMass q P₁ ≤ 2*((Fintype.card V:ℝ)*Real.exp (-q*Fintype.card V/80)) := by
    unfold maskBadMass
    convert (cutMask_any_bad_small A d q hq hq₁ hd.le sym hD hscale hsmall) using 1
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [P₁]
    split_ifs <;> simp_all
  have ha₂ : maskBadMass q P₂ ≤ (2:ℝ)^(Fintype.card V) * (Real.exp (-(q*(Fintype.card V:ℝ)^2)/(640*d))+
        Real.exp (-(q^2*(Fintype.card V:ℝ)^2)/640)) := by
    unfold maskBadMass
    convert (actual_non_cross_all_cuts_tail A sym d q hd hq hq₁ hD hscale hN hTri) using 1
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [P₂]
    split_ifs <;> simp_all
  have ha₃ : maskBadMass q P₃ ≤ (Fintype.card V:ℝ)^2*((Real.exp (4*d*q)+Real.exp (2*(Fintype.card V:ℝ)*q^2))/(2:ℝ)^k) := by
    unfold maskBadMass
    convert (physical_pivot_all_tails A d q hD hq hq₁ k) using 1
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [P₃]
    split_ifs <;> simp_all
  have ha₄ : maskBadMass q P₄ ≤ 2*Real.exp (-(q*(allFullHost A sym).card)*ε^2/4) := by
    unfold maskBadMass P₄ reservoirResidual
    exact mask_size_relative_tail q ε (allFullHost A sym) hq hq₁ hε hε₁
  have ha₅ : maskBadMass q P₅ ≤ 2*Real.exp (-(q*(allOffDiagonal : Finset (Sym2 V)).card)*ε^2/4) := by
    simpa only [maskBadMass,P₅] using mask_size_relative_tail q ε (allOffDiagonal : Finset (Sym2 V)) hq hq₁ hε hε₁
  have hb₂ := maskBadMass_or q hq hq₁ P₁ P₂
  have hb₃ := maskBadMass_or q hq hq₁ (fun b => P₁ b∨P₂ b) P₃
  have hb₄ := maskBadMass_or q hq hq₁ (fun b => (P₁ b∨P₂ b)∨P₃ b) P₄
  have hb₅ := maskBadMass_or q hq hq₁ (fun b => ((P₁ b∨P₂ b)∨P₃ b)∨P₄ b) P₅
  exact hs.trans (hb₅.trans (add_le_add (hb₄.trans (add_le_add (hb₃.trans
      (add_le_add (hb₂.trans (add_le_add ha₁ ha₂)) ha₃)) ha₄)) ha₅))

end JSP960.BookPrivateCavity.SameM.Reservoir

