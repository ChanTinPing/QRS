module

public import Mathlib.Data.Sym.Sym2
public import BookPrivateCavitySameMReservoirCrossAvailability
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {K : Type*} [Fintype K] [DecidableEq K]

def maskCard (T : Finset K) (b : K → Bool) : ℕ :=
  (T.filter fun x => b x=true).card

noncomputable def maskWeight (q : ℝ) (b : K → Bool) : ℝ :=
  ∏ x, if b x=true then q else 1-q

omit [DecidableEq K] in
theorem maskWeight_nonneg (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (b : K → Bool) :
    0≤maskWeight q b := by
  apply Finset.prod_nonneg
  intro x _
  split <;> linarith

theorem mask_exp_neg_card (T : Finset K) (b : K→Bool) :
    Real.exp (-(maskCard T b:ℝ)) =
      ∏ x : K, if x∈T ∧ b x=true then Real.exp (-1) else 1 := by
  rw [← Finset.prod_filter]
  have he : (Finset.univ.filter (fun x : K => x∈T ∧ b x=true)) = T.filter (fun x => b x=true) := by ext x; simp
  rw [he,Finset.prod_const,← Real.exp_natCast_mul]
  congr 1
  simp [maskCard]

theorem mask_mgf_lower (q : ℝ) (T : Finset K) :
    (∑ b : K→Bool, maskWeight q b * Real.exp (-(maskCard T b:ℝ))) =
      (1-q*(1-Real.exp (-1)))^T.card := by
  simp_rw [maskWeight,mask_exp_neg_card,←Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (x : K) (b : Bool) => (if b=true then q else 1-q) *
    (if x∈T ∧ b=true then Real.exp (-1) else 1))]
  have h (x : K) : (∑ b : Bool, (if b=true then q else 1-q) *
      (if x∈T ∧ b=true then Real.exp (-1) else 1)) =
      if x∈T then 1-q*(1-Real.exp (-1)) else 1 := by
    by_cases hx : x∈T <;> simp [hx,Fintype.univ_bool]
    ring
  simp only [h,←Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.prod_const]

theorem mask_lower_tail (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (T : Finset K) :
    (∑ b : K→Bool, if (maskCard T b:ℝ) < q*T.card/2 then maskWeight q b else 0) ≤
      Real.exp (-(q*T.card)/8) := by
  have hx : (1-Real.exp (-1))≥(5/8:ℝ) := by
    have he : (8/3:ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤1 by norm_num) 4
      norm_num [Finset.sum_range_succ,Nat.factorial] at this ⊢
      exact this
    rw [Real.exp_neg]
    have hp := Real.exp_pos 1
    have ht : (Real.exp 1)⁻¹≤(3/8:ℝ) := (inv_le_comm₀ hp (by norm_num)).2 (by norm_num; exact he)
    linarith
  calc
    _ ≤ ∑ b : K→Bool, Real.exp (q*T.card/2) *
        (maskWeight q b*Real.exp (-(maskCard T b:ℝ))) := by
      refine Finset.sum_le_sum fun b _ => ?_
      have hw := maskWeight_nonneg q hq hq₁ b
      by_cases hb : (maskCard T b:ℝ)<q*T.card/2
      · rw [ite_eq_left hb]
        have hpos : 1 ≤ Real.exp (q*T.card/2-(maskCard T b:ℝ)) :=
          Real.one_le_exp (by linarith)
        rw [sub_eq_add_neg,Real.exp_add] at hpos
        have hh := mul_le_mul_of_nonneg_left hpos hw
        linarith only [show Real.exp (q*↑T.card/2)*(maskWeight q b*Real.exp (-↑(maskCard T b))) =
          maskWeight q b*(Real.exp (q*↑T.card/2)*Real.exp (-↑(maskCard T b))) by ring, hh]
      · rw [ite_eq_right hb]
        positivity
    _ = Real.exp (q*T.card/2)*(1-q*(1-Real.exp (-1)))^T.card := by
      rw [← Finset.mul_sum,mask_mgf_lower]
    _ ≤ Real.exp (-(q*T.card)/8) := by
      have hqexp : 1-q*(1-Real.exp (-1))≤Real.exp (-(q*(5/8))) := by
        have hmono := mul_le_mul_of_nonneg_left hx hq
        linarith [Real.add_one_le_exp (-(q*(5/8)))]
      have ha : 0≤1-q*(1-Real.exp (-1)) := by
        nlinarith [mul_nonneg hq (Real.exp_pos (-1)).le]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hqexp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      apply le_of_eq
      congr 1
      ring

theorem mask_lower_tail_of_roster (q : ℝ) (hq : 0≤q) (hq₁ : q≤1) (T : Finset K)
    (a : ℝ) (ha : a≤q*T.card/2) :
    (∑ b : K→Bool, if (maskCard T b:ℝ) < a then maskWeight q b else 0) ≤
      Real.exp (-a/4) := by
  refine (le_trans (Finset.sum_le_sum fun b _ => ?_) (mask_lower_tail q hq hq₁ T)).trans ?_
  · by_cases hb : (maskCard T b:ℝ)<a
    · rw [ite_eq_left hb,ite_eq_left (hb.trans_le ha)]
    · rw [ite_eq_right hb]
      split
      · exact maskWeight_nonneg q hq hq₁ _
      · rfl
  · exact Real.exp_le_exp.mpr (by linarith)

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cutMaskSites (A : V→V→Bool) (S : Finset V) : Finset (Sym2 V) :=
  (availableExposedCut A S).image Sym2.mk.uncurry

theorem cutMaskSites_card (A : V→V→Bool) (S : Finset V) :
    (cutMaskSites A S).card=(availableExposedCut A S).card := by
  classical
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  rcases Sym2.mk_eq_mk_iff.mp hxy with he|he
  · exact he
  · have hxm := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    have hym := Finset.mem_product.mp (Finset.mem_filter.mp hy).1
    have hh : x.1 = y.2 := congrArg Prod.fst he
    exact False.elim ((Finset.mem_compl.mp hym.2) (hh ▸ hxm.1))

theorem actual_cut_mask_lower_tail [Fintype (Sym2 V)] (A : V→V→Bool) (S : Finset V) (d q : ℝ)
    (hq : 0≤q) (hq₁ : q≤1) (hd : 0≤d) (hSym : ∀ x y,A x y=A y x)
    (hD : ∀ x,degreeReal A x≤d)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V) (hS : (S.card:ℝ)≤Fintype.card V/2) :
    (∑ b : Sym2 V→Bool,
      if (maskCard (cutMaskSites A S) b:ℝ)<q*S.card*(Fintype.card V-S.card)/10
      then maskWeight q b else 0)≤
      Real.exp (-(q*S.card*(Fintype.card V-S.card))/40) := by
  have ha := availableExposedCut_fraction A S d hd hSym hD hscale hS
  rw [←cutMaskSites_card A S] at ha
  have hb := mul_le_mul_of_nonneg_left ha hq
  have h := mask_lower_tail_of_roster q hq hq₁ (cutMaskSites A S)
    (q*S.card*(Fintype.card V-S.card)/10) (by linarith)
  refine h.trans_eq ?_
  congr 1
  ring

end JSP960.BookPrivateCavity.SameM.Reservoir

