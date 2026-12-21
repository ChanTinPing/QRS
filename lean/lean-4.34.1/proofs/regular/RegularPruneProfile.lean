module

public import RegularPlantedTotal
public import RegularNearWindow
public import Response.Regular.ProfileExpansion
public import Response.Regular.TwinErrors
@[expose] public section

/-! The empirical tape law needs no parity restriction. In particular,
a matched pair of distinct reversed labels can have odd multiplicity. -/
open Finset Filter Real Equiv Response.ER Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted

variable {V E C : Type} [Fintype C] [LinearOrder C] [Fintype V] [Fintype E]
    {n k : ℕ} {p η : ℝ} {g : FixedInput C n p}

structure RegularTape (g : FixedInput C n p) (η : ℝ) (x : StarTape V C (n+1)) : Prop where
  pos : 0 < Fintype.card V
  live : viable x
  rel : ∀ w, g.law.w w ≤ exp η * (Low.sample x pos).w w ∧
    (Low.sample x pos).w w ≤ exp η * g.law.w w

namespace RegularTape
variable {x : StarTape V C (n+1)} (P : RegularTape g η x)

def ports := inducedLaw wordLabel (Low.sample x P.pos)

theorem port_type (φ : E × Bool ≃ V × Fin (n+1)) :
    Typical (E × Bool) P.ports (histogram (tapePort x ∘ φ)) :=
  Low.label_type φ wordLabel (Low.sample_type x P.pos)

theorem close (a : Option C × Option C) :
    (inducedLaw wordLabel g.law).w a ≤ exp η * P.ports.w a ∧
    P.ports.w a ≤ exp η * (inducedLaw wordLabel g.law).w a :=
  ⟨induced_domination wordLabel (fun x => (P.rel x).1) a,
    induced_domination wordLabel (fun x => (P.rel x).2) a⟩

theorem support (a : Option C × Option C) (h : 0 < P.ports.w a) :
    (inducedLaw wordLabel g.law).w a =
      plantedLetter C p a.1 * plantedLetter C p a.2 / q p (Fintype.card C) := by
  have t := h.trans_le (P.close a).2
  rw [g.induced] at t ⊢
  split
  · rfl
  · rename_i h'
    simp [h'] at t

theorem upper (a : Option C × Option C) :
    P.ports.w a * q p (Fintype.card C) ≤ exp η * (plantedLetter C p a.1 * plantedLetter C p a.2) := by
  rcases (P.ports.nonneg a).eq_or_lt with e|h
  · rw [← e,zero_mul]
    exact mul_nonneg (exp_pos _).le (mul_nonneg (g.letter _).le (g.letter _).le)
  have t := (P.close a).2
  rw [P.support a h,← mul_div_assoc] at t
  exact (le_div_iff₀ g.qpos).mp t

theorem port_floor (he : η ≤ 1) (hl : ∀ a, 2/5 ≤ Fintype.card C * plantedLetter C p a)
    (a : Option C × Option C) (pos : 0 < P.ports.w a) :
    exp 1 ≤ 100 * (Fintype.card C:ℝ)^2 * P.ports.w a := by
  have e := (P.close a).1
  rw [P.support a pos] at e
  have qle : q p (Fintype.card C) ≤ 1 := sub_le_self _ (by positivity)
  have b := (div_le_iff₀ g.qpos).mp e
  have c := b.trans (mul_le_of_le_one_right (mul_pos (exp_pos _) pos).le qle)
  have l := c.trans (mul_le_mul_of_nonneg_right
    ((exp_le_exp.mpr he).trans exp_one_lt_three.le) pos.le)
  have w := mul_le_mul (hl a.1) (hl a.2) (by norm_num) ((by norm_num : (0:ℝ) ≤ 2/5).trans (hl _))
  linarith only [w,mul_le_mul_of_nonneg_left l
    (show 0 ≤ (Fintype.card C:ℝ)^2 by positivity),exp_one_lt_three]

include P in
theorem large (he : η ≤ 1) (hl : ∀ a, 2/5 ≤ Fintype.card C * plantedLetter C p a)
    (φ : E × Bool ≃ V × Fin (n+1)) :
    largeClasses (exposurePrice (Fintype.card C) (n+1) (Fintype.card V)) x := by
  intro w _
  let a := tapePort x w
  have eq : colourSize (tapePort x) a = histogram (tapePort x ∘ φ) a := by
    rw [colourSize,← Fintype.card_subtype]
    apply Fintype.card_congr
    exact (φ.subtypeEquiv (fun _ => Iff.rfl)).symm
  have b := P.port_type φ a
  rw [← eq,Fintype.card_congr φ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_comm
    (Fintype.card V:ℝ)] at b
  have p0 : 0 < (colourSize (tapePort x) a:ℝ) := by
    exact_mod_cast card_pos.mpr (show (univ.filter fun z => tapePort x z = a).Nonempty from
      ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have u := p0.trans_eq b
  have t := P.port_floor he hl a (pos_of_mul_pos_right u (by positivity))
  have v := pos_of_mul_pos_left u (P.ports.nonneg _)
  unfold exposurePrice
  change _ ≤ _ * (colourSize (tapePort x) a:ℝ)
  rw [b,← mul_assoc,div_mul_cancel₀ _ v.ne']
  exact t

include P in
theorem colour_floor (he : η ≤ 1)
    (hl : ∀ a, 2/5 ≤ Fintype.card C * plantedLetter C p a)
    (φ : E × Bool ≃ V × Fin (n+1)) :
    Coloured.floor (tapePort x) univ
      (2*((Fintype.card (V × Fin (n+1)):ℝ)*Coloured.density (Fintype.card C))) := by
  intro w _
  let a := tapePort x w
  have eq : colourSize (tapePort x) a = histogram (tapePort x ∘ φ) a := by
    rw [colourSize,← Fintype.card_subtype]
    apply Fintype.card_congr
    exact (φ.subtypeEquiv (fun _ => Iff.rfl)).symm
  have b := P.port_type φ a
  rw [← eq,Fintype.card_congr φ] at b
  have p0 : 0 < (colourSize (tapePort x) a:ℝ) := by
    exact_mod_cast card_pos.mpr (show (univ.filter fun z => tapePort x z = a).Nonempty from
      ⟨w,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have t := P.port_floor he hl a (pos_of_mul_pos_right (p0.trans_eq b) (by positivity))
  have hk : 0 < (Fintype.card C:ℝ) := by exact_mod_cast (show 0 < Fintype.card C from
    lt_of_lt_of_le (by decide : 0 < 2) g.many)
  simp only [eq_comm (a:=tapePort x w)]
  change _ ≤ (colourSize (tapePort x) a:ℝ)
  rw [b,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold Coloured.density
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [t,add_one_le_exp 1]

end RegularTape

open Marked

theorem regular_window (g : FixedInput (Fin k) n p)
    (τ : (N : ℕ) → socket N (n+1) → socket N (n+1))
    (ε : ℕ → ℝ)
    (h : Normalized τ Prod.swap portPair (singleTilt k n p ε) (starLaw p))
    (hη : 0 < η) :
    ∀ᶠ N in admissible (n+1), ∀ x : Fin N → Star k (n+1),
      singleTilt k n p ε N (histogram x) ≠ 0 → RegularTape g η x := by
  let l := admissible (n+1)
  have every : ∀ᶠ N in l, ∀ w : Star k (n+1), ∀ x : Fin N → Star k (n+1),
      singleTilt k n p ε N (histogram x) ≠ 0 →
      starLaw p w ≤ exp η * ((histogram x w:ℝ)/N) ∧
      (histogram x w:ℝ)/N ≤ exp η * starLaw p w := by
    refine eventually_all.mpr fun w => ?_
    rcases (g.law.nonneg w).eq_or_lt with he|hp
    · have eq : starLaw p w = 0 := he.symm
      filter_upwards [h.support] with N hn x hx
      simp [hn x hx w eq,eq]
    have wpos : 0 < starLaw p w := hp
    have low := exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
    have high := one_lt_exp_iff.mpr hη
    filter_upwards [h.central w _ (mul_pos (sub_pos.mpr low) wpos),
      h.central w _ (mul_pos (sub_pos.mpr high) wpos)] with N a b x hx
    have t := (abs_lt.mp (a x hx)).1
    have u := (abs_lt.mp (b x hx)).2
    rw [← inv_mul_le_iff₀ (exp_pos η),← exp_neg]
    constructor <;> linarith
  filter_upwards [every,(eventually_gt_atTop 0).filter_mono
    (show l ≤ atTop from inf_le_left)] with N hn hN x hx
  refine ⟨by simpa,?_,?_⟩
  · obtain ⟨y,rfl⟩ := windowTilt_preimage _ _ _ _ hx
    exact fun v => (y v).property
  · intro w
    simpa only [Low.sample,Fintype.card_fin,FixedInput.law,starDist] using hn w x hx

end Response.Regular.PairingLimit.Planted
