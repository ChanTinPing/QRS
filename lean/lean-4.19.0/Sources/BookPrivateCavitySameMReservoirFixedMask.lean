module

public import BookPrivateCavitySameMReservoirMaskEnvelope
public import BookPrivateCavitySameMReservoirFourierInput
public import Mathlib.Data.Sym.Card
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Filter
open scoped Topology BigOperators

noncomputable def fixedMaskQ (n : ℝ) : ℝ := n^(-7/16:ℝ)
noncomputable def fixedMaskEpsilon (n : ℝ) : ℝ := n^(-1/32:ℝ)
noncomputable def fixedMaskK (n : ℝ) : ℕ := ⌈n^(1/4:ℝ)⌉₊

theorem fixed_mask_power_identities (n : ℝ) (hn : 0<n) :
    fixedMaskQ n*n=n^(9/16:ℝ) ∧
    fixedMaskQ n*n^2=n^(25/16:ℝ) ∧
    (fixedMaskQ n)^2*n^2=n^(9/8:ℝ) ∧
    (fixedMaskQ n)^2*n=n^(1/8:ℝ) ∧
    n^(1/2:ℝ)*fixedMaskQ n=n^(1/16:ℝ) ∧
    n^(3/2:ℝ)*fixedMaskQ n*(fixedMaskEpsilon n)^2=n ∧
    n^2*fixedMaskQ n*(fixedMaskEpsilon n)^2=n^(3/2:ℝ) := by
  unfold fixedMaskQ fixedMaskEpsilon
  have hh (r : ℝ) : (n^r)^2=n^(r*2) := (Real.rpow_mul_natCast hn.le r 2).symm
  simp only [hh]
  have hA (a : ℝ) : n^a*n=n^(a+1) := by
    rw [Real.rpow_add hn,Real.rpow_one]
  have hB (a : ℝ) : n^a*n^2=n^(a+2) := by
    rw [Real.rpow_add hn,Real.rpow_two]
  constructor
  · rw [hA]; norm_num
  constructor
  · rw [hB]; norm_num
  constructor
  · rw [hB]; norm_num
  constructor
  · rw [hA]; norm_num
  constructor
  · rw [←Real.rpow_add hn]; norm_num
  constructor
  · rw [←Real.rpow_add hn,←Real.rpow_add hn]
    norm_num [Real.rpow_one]
  · rw [←Real.rpow_two n,←Real.rpow_add hn,←Real.rpow_add hn]
    norm_num

theorem fixed_mask_exp2 (k : ℕ) : (2:ℝ)^k = Real.exp (Real.log 2*(k:ℝ)) := by
  rw [mul_comm,Real.exp_natCast_mul,Real.exp_log (by norm_num)]

theorem fixed_mask_envelope_dominates (n d m H : ℝ) (N : ℕ) (hN : n=N) (hn : 1≤n)
    (hd : 0<d) (hdn : d≤n^(1/2:ℝ)) (hm : n^(3/2:ℝ)/8≤m) (hH : n^2/8≤H) :
    let q := fixedMaskQ n
    let ε := fixedMaskEpsilon n
    let k := fixedMaskK n
    2*(n*Real.exp (-q*n/80)) +
      ((2:ℝ)^N * (Real.exp (-(q*n^2)/(640*d))+
        Real.exp (-(q^2*n^2)/640)))+
      (n^2*((Real.exp (4*d*q)+Real.exp (2*n*q^2))/(2:ℝ)^k))+
      2*Real.exp (-(q*m)*ε^2/4) +
      2*Real.exp (-(q*H)*ε^2/4) ≤ physicalMaskEnvelope n := by
  dsimp only
  set q := fixedMaskQ n
  set ε := fixedMaskEpsilon n
  set k := fixedMaskK n
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := fixed_mask_power_identities n (by linarith)
  have hnd : 0<n^(1/2:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hq : 0≤q := Real.rpow_nonneg (by linarith) _
  have hε : 0≤ε := Real.rpow_nonneg (by linarith) _
  have hnRatio : q*n^2/(640*d)≥n^(17/16:ℝ)/640 := by
    have hdp := mul_le_mul_of_nonneg_left hdn (show 0≤n^(17/16:ℝ) by positivity)
    have hp : n^(17/16:ℝ)*n^(1/2:ℝ)=n^(25/16:ℝ) := by rw [←Real.rpow_add (by linarith : 0<n)]; norm_num
    rw [hp] at hdp
    change n^(17/16:ℝ)/640≤q*n^2/(640*d)
    rw [le_div_iff₀ (by positivity),h2]
    linarith only [hdp,show n^(17/16:ℝ)/640*(640*d)= n^(17/16:ℝ)*d by ring]
  have hPowLower : Real.log 2*n^(1/4:ℝ) ≤ Real.log 2*(k:ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  have hshift1 : 4*d*q≤4*n^(1/16:ℝ) := by nlinarith [mul_le_mul_of_nonneg_right hdn hq,h5]
  have hshift2 : 2*n*q^2=2*n^(1/8:ℝ) := by rw [←h4]; ring
  have ht1 : n/32≤(q*m)*ε^2/4 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hq) (sq_nonneg ε)
    nlinarith only [hh,h6]
  have ht2 : n^(3/2:ℝ)/32≤(q*H)*ε^2/4 := by
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hq) (sq_nonneg ε)
    nlinarith only [hh,h7]
  unfold physicalMaskEnvelope
  rw [show -q*n/80= -n^(9/16:ℝ)/80 by rw [neg_mul,h1],fixed_mask_exp2 N,←hN,mul_add,←Real.exp_add,←Real.exp_add]
  refine add_le_add (add_le_add (add_le_add (add_le_add le_rfl (add_le_add ?_ ?_)) ?_) ?_) ?_
  · apply Real.exp_le_exp.mpr
    rw [neg_div]
    exact add_le_add_right (neg_le_neg hnRatio) _
  · apply Real.exp_le_exp.mpr

    rw [h3,sub_eq_add_neg,neg_div]
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg n)
    rw [fixed_mask_exp2 k,add_div,←Real.exp_sub,←Real.exp_sub,hshift2]
    apply add_le_add <;> apply Real.exp_le_exp.mpr <;> linarith
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

theorem allOffDiagonal_real_lower (hN : 2≤Fintype.card V) :
    ((Fintype.card V:ℝ)^2)/8≤((allOffDiagonal:Finset (Sym2 V)).card:ℝ) := by
  have hEq : (allOffDiagonal:Finset (Sym2 V)) =
      (Finset.univ : Finset V).offDiag.image (Function.uncurry Sym2.mk) := by
    ext e
    refine Sym2.inductionOn e fun x y => ?_
    constructor
    · intro h
      have hxy : x≠y := fun he => (Finset.mem_filter.mp h).2 (Sym2.mk_isDiag_iff.mpr he)
      exact Finset.mem_image.mpr ⟨(x,y),by simp [hxy],rfl⟩
    · intro h
      obtain ⟨p,hp,hE⟩ := Finset.mem_image.mp h
      have hxy : p.1≠p.2 := by simpa using hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [←hE]
      change ¬(Sym2.mk p.1 p.2).IsDiag
      exact fun hd => hxy (Sym2.mk_isDiag_iff.mp hd)
  rw [hEq,Sym2.card_image_offDiag,Finset.card_univ]
  have hh := Nat.pow_le_choose (α:=ℝ) 2 (Fintype.card V)
  have he : Fintype.card V+1-2=Fintype.card V-1 := by omega
  rw [he,Nat.cast_sub (by omega : 1≤Fintype.card V),Nat.cast_one] at hh
  norm_num [Nat.factorial_succ] at hh
  have hn : (2:ℝ)≤Fintype.card V := by exact_mod_cast hN
  have hg : ((Fintype.card V:ℝ)^2)/8≤((Fintype.card V:ℝ)-1)^2/2 := by
    have hmul := mul_nonneg (show 0≤(Fintype.card V:ℝ)-2 by linarith)
      (show 0≤3*(Fintype.card V:ℝ)-2 by linarith)
    nlinarith
  exact hg.trans hh

theorem fixed_mask_physical_fourier_bad (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (d : ℝ) (hd : 0<d) (hD : ∀x,degreeReal A x≤d)
    (hN : 10≤Fintype.card V) (hscale : d^2≤(3/5:ℝ)*Fintype.card V)
    (hM : (Fintype.card V:ℝ)^(3/2:ℝ)/8≤(allFullHost A sym).card)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (hSmall : (Fintype.card V:ℝ)*Real.exp (-(Fintype.card V:ℝ)^(9/16:ℝ)/80)≤1/2) :
    let n := (Fintype.card V:ℝ)
    maskBadMass (fixedMaskQ n)
      (fun b => ¬PhysicalFourierInput A sym (fixedMaskQ n) (fixedMaskEpsilon n) (fixedMaskK n) b) ≤
        physicalMaskEnvelope n := by
  dsimp only
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  let ε := fixedMaskEpsilon n
  let k := fixedMaskK n
  have hn : 1≤n := by
    have hh : 1≤Fintype.card V := by omega
    change (1:ℝ)≤(Fintype.card V:ℝ)
    exact_mod_cast hh
  have hn0 : 0<n := by linarith
  have hq : 0≤q := Real.rpow_nonneg hn0.le _
  have hq₁ : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num)
  have hε : 0<ε := Real.rpow_pos_of_pos hn0 _
  have hε₁ : ε≤2 := (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num : (-1/32:ℝ)≤0)).trans (by norm_num)
  have hSmall' : n*Real.exp (-q*n/80)≤1/2 := by
    rw [neg_mul,(fixed_mask_power_identities n hn0).1]
    exact hSmall
  have hs := physical_mask_all_checks A sym d q ε k hd hq hq₁ hD hscale hN hε hε₁ hTri hSmall'
  have hs' := maskBadMass_mono q hq hq₁ (fun b => ¬PhysicalFourierInput A sym q ε k b)
    (fun b => ¬PhysicalMaskChecks A sym q ε k b)
    (fun b h Hb => h (physical_checks_to_fourier A sym q ε k b hq hε.le (by omega) hTri Hb))
  have hdn : d≤n^(1/2:ℝ) := by
    have hs : 0≤n^(1/2:ℝ) := by positivity
    have he : (n^(1/2:ℝ))^2=n := by rw [← Real.rpow_mul_natCast hn0.le]; norm_num [Real.rpow_one]
    have hh : d^2≤(n^(1/2:ℝ))^2 := by rw [he]; change d^2≤(3/5:ℝ)*n at hscale; linarith
    exact le_of_not_gt (fun h => (not_lt_of_ge hh) (pow_lt_pow_left₀ h hs (by norm_num)))
  exact hs'.trans (hs.trans (fixed_mask_envelope_dominates n d (allFullHost A sym).card
    (allOffDiagonal : Finset (Sym2 V)).card (Fintype.card V) rfl hn hd hdn hM
      (allOffDiagonal_real_lower (by omega : 2≤Fintype.card V))))

theorem fixed_mask_small_eventual :
    ∀ᶠ n : ℝ in atTop, n*Real.exp (-n^(9/16:ℝ)/80)≤1/2 := by
  have h := rpow_stretch_exp_to_zero (1/80) (9/16) 1 (by norm_num) (by norm_num)
  have ht := h.eventually_le_const (by norm_num : (0:ℝ)<1/2)
  filter_upwards [ht] with x hx
  simpa only [Real.rpow_one,show (-(1/80:ℝ))*x^(9/16:ℝ)= -x^(9/16:ℝ)/80 by ring] using hx

end JSP960.BookPrivateCavity.SameM.Reservoir

