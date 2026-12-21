module

public import Response.Regular.ProfilePorts
public import Response.Regular.UniformExpansion
@[expose] public section

open Finset Real Filter Topology Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular
variable {C V E : Type} [Fintype C] [LinearOrder C] [Fintype V] [Fintype E]
    {n : ℕ} {p η : ℝ} {g : FixedInput C n p}

omit [LinearOrder C] in
theorem letter_lower (hk : 6 ≤ (Fintype.card C:ℝ))
    (i : p ∈ Set.Icc (endpoint (Fintype.card C) (3/5)) (endpoint (Fintype.card C) (2/5)))
    (a : Option C) : 2/5 ≤ Fintype.card C * plantedLetter C p a := by
  let k := (Fintype.card C:ℝ)
  have kp : 0 < k := by exact lt_of_lt_of_le (by norm_num) hk
  have km : 0 < k-1 := by unfold k; linarith
  obtain ⟨lo,hi⟩ := i
  unfold endpoint at lo hi
  rw [div_le_iff₀ kp] at lo
  rw [le_div_iff₀ kp] at hi
  cases a with
  | none =>
    have t : 2/5 ≤ k*(2/5/(k-1)) := by field_simp; linarith
    unfold k at *
    unfold plantedLetter
    linarith only [mul_le_mul_of_nonneg_left hi kp.le,t]
  | some c =>
    have t : 3/5/(k-1) ≤ 3/5 := by field_simp; unfold k; linarith
    unfold k at *
    unfold plantedLetter
    linarith only [lo,t]

namespace StarProfile
variable (P : StarProfile V E g η)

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

variable [DecidableEq V]

theorem large (he : η ≤ 1) (hl : ∀ a, 2/5 ≤ Fintype.card C * plantedLetter C p a)
    (φ : E × Bool ≃ V × Fin (n+1)) {x : StarTape V C (n+1)} (h : x ∈ typeSet V P.t) :
    largeClasses (exposurePrice (Fintype.card C) (n+1) (Fintype.card V)) x := by
  intro w _
  let a := tapePort x w
  have eq : colourSize (tapePort x) a = histogram (tapePort x ∘ φ) a := by
    rw [colourSize,← Fintype.card_subtype]
    apply Fintype.card_congr
    exact (φ.subtypeEquiv (fun _ => Iff.rfl)).symm
  have b := P.port_type φ h a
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

end StarProfile
end Response.Regular
