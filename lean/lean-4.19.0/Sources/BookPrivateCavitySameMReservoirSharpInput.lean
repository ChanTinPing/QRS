module

public import BookPrivateCavitySameMReservoirSharpSizeProbability
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def fixedBlockedK (n : ℝ) : ℕ := ⌈n^(19/16:ℝ)⌉₊

structure PhysicalSharpInput (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool) : Prop where
  ordinary : PhysicalFourierInput A sym (fixedMaskQ (Fintype.card V)) (fixedMaskEpsilon (Fintype.card V))
    (fixedMaskK (Fintype.card V)) b
  lower : (1-fixedMaskEpsilon (Fintype.card V))*fixedMaskQ (Fintype.card V)*(freeFullSites A).card≤
      ((physicalReservoir A sym b).card:ℝ)
  upper : ((physicalReservoir A sym b).card:ℝ)≤
    (1+fixedMaskEpsilon (Fintype.card V))*fixedMaskQ (Fintype.card V)*(freeFullSites A).card+
      (fixedBlockedK (Fintype.card V):ℝ)

set_option maxHeartbeats 1000000 in
theorem physical_sharp_mask_bad (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (d : ℝ) (hd : 0<d) (hD : ∀x,degreeReal A x≤d)
    (hN : 10≤Fintype.card V) (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hMlo : (Fintype.card V:ℝ)^(3/2:ℝ)/8≤(allFullHost A sym).card)
    (hMhi : ((allFullHost A sym).card:ℝ) ≤ (Fintype.card V:ℝ)^(3/2:ℝ))
    (hZ : (Fintype.card V:ℝ)^2/8≤(freeFullSites A).card)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (hSmall : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2) :
    let n := (Fintype.card V:ℝ)
    maskBadMass (fixedMaskQ n) (fun b => ¬PhysicalSharpInput A sym b) ≤
      physicalMaskEnvelope n + 2*Real.exp (-n^(3/2:ℝ)/32) +
        Real.exp (16*n^(9/8:ℝ)-Real.log 2 * n^(19/16:ℝ)) := by
  dsimp only
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  let ε := fixedMaskEpsilon n
  let k := fixedBlockedK n
  let m := ((allFullHost A sym).card:ℝ)
  let Z := ((freeFullSites A).card:ℝ)
  let R := (1+ε)*q*m
  let Bad₁ (b : Sym2 V→Bool) := ¬PhysicalFourierInput A sym q ε (fixedMaskK n) b
  let Bad₂ (b : Sym2 V→Bool) := ε*(q*Z) < |(maskCard (freeFullSites A) b:ℝ)-q*Z|
  let Bad₃ (b : Sym2 V→Bool) := (reservoirResidual A sym b:ℝ)≤R ∧
      k≤((physicalReservoir A sym b).filter (fun e=>e∈blockedFullSites A)).card
  have hn : 1≤n := by
    change (1:ℝ)≤(Fintype.card V:ℝ)
    exact_mod_cast (show 1≤Fintype.card V by omega)
  have hn0 : 0<n := by linarith
  have hq : 0≤q := by exact Real.rpow_nonneg hn0.le _
  have hq₁ : q≤1 := by exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hε : 0<ε := by exact Real.rpow_pos_of_pos hn0 _
  have hε₁ : ε≤1 := by exact Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hm : 0≤m := by positivity
  have hR : R≤2*q*n^(3/2:ℝ) := by
    calc
      _ ≤ 2*q*m := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (by linarith : 1+ε≤2) hq) hm
      _ ≤ _ := mul_le_mul_of_nonneg_left hMhi (by positivity)
  have hBound := maskBadMass_mono q hq hq₁ (fun b => ¬PhysicalSharpInput A sym b)
    (fun b => (Bad₁ b ∨ Bad₂ b) ∨ Bad₃ b) (by
    intro b h
    by_contra! hA
    have h1 : PhysicalFourierInput A sym q ε (fixedMaskK n) b := not_not.mp hA.1.1
    have h2 : |(maskCard (freeFullSites A) b:ℝ)-q*Z|≤ε*(q*Z) := le_of_not_gt hA.1.2
    have h3 : ((physicalReservoir A sym b).filter (fun e=>e∈blockedFullSites A)).card≤k := by
      exact le_of_lt (lt_of_not_ge (fun hK => hA.2 ⟨h1.residual_hi,hK⟩))
    obtain ⟨ha,hb⟩ := physical_sharp_available_of_checks A sym b q ε k hTri h2 h3
    exact h ⟨h1,ha,hb⟩)
  have hB₁ : maskBadMass q Bad₁≤physicalMaskEnvelope n :=
    fixed_mask_physical_fourier_bad A sym d hd hD hN hscale hMlo hTri hSmall
  have hB₂ : maskBadMass q Bad₂≤2*Real.exp (-n^(3/2:ℝ)/32) := by
    have hh : maskBadMass q Bad₂≤2*Real.exp (-(q*Z)*ε^2/4) := by
      simpa only [maskBadMass,Bad₂,Z] using mask_size_relative_tail q ε (freeFullSites A)
        hq hq₁ hε (hε₁.trans (by norm_num))
    refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ hq) (sq_nonneg ε)
    have hh := (fixed_mask_power_identities n hn0).2.2.2.2.2.2
    change n^2*q*ε^2=n^(3/2:ℝ) at hh
    linarith only [show (q*n^2/8)*ε^2 = n^(3/2:ℝ)/8 by rw [←hh]; ring,
      show q*(n^2/8)*ε^2≤q*Z*ε^2 from ht,
      show -(q*Z)*ε^2/4= -(q*Z*ε^2)/4 by ring]
  have hB₃ : maskBadMass q Bad₃≤Real.exp (16*n^(9/8:ℝ)-Real.log 2*n^(19/16:ℝ)) := by
    have hh : maskBadMass q Bad₃≤Real.exp (8*d*R*q)/(2:ℝ)^k :=
      physical_blocked_extra_tail A sym d q R hq hq₁ hd.le hD hTri k
    refine hh.trans ?_
    rw [fixed_mask_exp2 k,←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have hd₁ : d≤n^(1/2:ℝ) := by
      have ha : (n^(1/2:ℝ))^2=n := by rw [←Real.rpow_mul_natCast hn0.le]; norm_num [Real.rpow_one]
      have hb : d^2≤n := by change d^2≤(3/5:ℝ)*n at hscale; linarith
      apply le_of_not_gt
      intro hn'
      have hh := pow_lt_pow_left₀ hn' (Real.rpow_pos_of_pos hn0 (1/2:ℝ)).le (by norm_num : 2≠0)
      rw [ha] at hh
      exact (not_lt_of_ge hb) hh
    have h3 := (fixed_mask_power_identities n hn0).2.2.1
    change q^2*n^2=n^(9/8:ℝ) at h3
    have he : n^(1/2:ℝ)*n^(3/2:ℝ)=n^2 := by rw [←Real.rpow_add hn0]; norm_num [Real.rpow_two]
    have hRq : 8*d*R*q≤16*n^(9/8:ℝ) := by
      calc
        _ ≤ 8*d*(2*q*n^(3/2:ℝ))*q := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hR (by positivity)) hq
        _ ≤ 8*n^(1/2:ℝ)*(2*q*n^(3/2:ℝ))*q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd₁ (by norm_num))
            (by positivity)) hq
        _ = _ := by rw [←h3,←he]; ring
    have hk := mul_le_mul_of_nonneg_left (Nat.le_ceil (n^(19/16:ℝ))) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    change Real.log 2*n^(19/16:ℝ)≤Real.log 2*(k:ℝ) at hk
    linarith
  exact hBound.trans ((maskBadMass_or q hq hq₁ (fun b => Bad₁ b∨Bad₂ b) Bad₃).trans
    (add_le_add ((maskBadMass_or q hq hq₁ Bad₁ Bad₂).trans (add_le_add hB₁ hB₂)) hB₃))

end JSP960.BookPrivateCavity.SameM.Reservoir

