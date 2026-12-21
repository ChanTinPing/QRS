module

public import Response.SATModel.InnerRoom
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh

-- The largest slot index in the exact sample table is 609.
set_option exponentiation.threshold 609
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

/-- The same one-sided rational bound applies to arbitrary moments
and to the first reciprocal; no unit range hypothesis is needed. -/
def quote (l : Table) (a b : ℕ) :=
  Batch.sumNat Prod.snd (fun i => 10^6*a^i.1/b^i.1) l

theorem quote_bound (l : Table) (h : purse l = 10^18) {hl : 0 < purse l}
    (a b : ℕ) (hb : 0 < b) (f : UnitInterval → ℝ)
    (hf : ∀ i,f (position i) = ((a:ℝ)/b)^i) :
    (quote l a b:ℝ)/10^24 ≤ (∫ s,f s ∂(law l hl).toMeasure) ∧
      (∫ s,f s ∂(law l hl).toMeasure) ≤ (quote l a b:ℝ)/10^24 + 0.000001 := by
  let w (i : Slot) : ℕ := 10^6*a^i.1/b^i.1
  have aux (i : Slot) :
      (w i:ℝ) ≤ f (position i.1) * 10^6 ∧
      f (position i.1) * 10^6 ≤ (w i:ℝ) + 1 := by
    have hbp : 0 < (b:ℝ)^i.1 := by exact_mod_cast pow_pos hb _
    rw [hf,div_pow,div_mul_eq_mul_div]
    constructor
    · rw [le_div_iff₀ hbp, mul_comm _ ((10:ℝ)^6)]
      exact_mod_cast Nat.div_mul_le_self (10^6*a^i.1) (b^i.1)
    · rw [div_le_iff₀ hbp,mul_comm _ ((10:ℝ)^6),mul_comm _ ((b:ℝ)^i.1)]
      exact_mod_cast (Nat.lt_mul_div_succ (10^6*a^i.1) (pow_pos hb _)).le
  have h₁ := (pack l).mono (fun i => (aux i).1)
  have h₂ := (pack l).mono (fun i => (aux i).2)
  rw [(pack l).scale] at h₁
  rw [(pack l).scale,(pack l).add,(pack l).constants] at h₂
  have hw : (pack l).total (fun i => (w i:ℝ)) = (quote l a b:ℝ) :=
    ((pack l).agree w).symm
  rw [hw] at h₁ h₂
  rw [show (pack l).mass = 10^18 from h] at h₂
  simp only [law_eval,h]
  push_cast at *
  constructor <;> linarith only [h₁,h₂]

theorem quoted_inv (l : Table) (h : purse l = 10^18) {hl : 0 < purse l} :
    reciprocal (law l hl) ≤ (quote l 32 31:ℝ)/10^24 + 0.000001 := by
  refine (quote_bound l h 32 31 (by decide) SATSign.invValue ?_).2
  intro i
  simp only [position,SATSign.invValue,←inv_pow,inv_div]
  norm_num

theorem quoted_pos (l : Table) (h : purse l = 10^18) {hl : 0 < purse l} (j : ℕ) :
    (quote l (31^j) (32^j):ℝ)/10^24 ≤ moment (law l hl) j ∧
    moment (law l hl) j ≤ (quote l (31^j) (32^j):ℝ)/10^24 + 0.000001 := by
  apply quote_bound l h _ _ (by positivity)
  intro i
  simp only [position,Nat.cast_pow,Nat.cast_ofNat,← div_pow,←pow_mul,mul_comm i]

theorem surrogate_cap :
    SAT.Regular (updateLaw surrogate) ∧ invMoment (updateLaw surrogate) ≤ 5 := by
  have hi := quoted_inv small small_mass (hl:=small_pos)
  have hm := (quoted_pos small small_mass (hl:=small_pos) 1).2
  have ui : (quote small 32 31:ℝ) ≤ 1199*10^22 := by
    exact_mod_cast (show quote small 32 31 ≤ 1199*10^22 by decide +kernel)
  have um : (quote small 31 32:ℝ) ≤ 309*10^21 := by
    exact_mod_cast (show quote small 31 32 ≤ 309*10^21 by decide +kernel)
  norm_num at hm
  have hi' : reciprocal surrogate ≤ 12 := by unfold surrogate;linarith only [hi,ui]
  have hm' : moment surrogate 1 ≤ 0.31 := by unfold surrogate;linarith only [hm,um]
  obtain ⟨hr,hu⟩ := update_cost surrogate_alive
  refine ⟨hr,?_⟩
  linarith only [hu,hm',mul_le_mul_of_nonneg_right hi' (moment_mem surrogate 1).1]

theorem pilot_cap : reciprocal trial ≤ 1.384 ∧
    0.8157 ≤ moment trial 1 ∧ moment trial 1 ≤ 0.816 ∧ moment trial 2 ≤ 0.7031 := by
  have hi := quoted_inv pilot pilot_mass (hl:=pilot_pos)
  have hm := quoted_pos pilot pilot_mass (hl:=pilot_pos) 1
  have ht := (quoted_pos pilot pilot_mass (hl:=pilot_pos) 2).2
  have ui : (quote pilot 32 31:ℝ) ≤ 13839*10^20 := by
    exact_mod_cast (show quote pilot 32 31 ≤ 13839*10^20 by decide +kernel)
  have lm : 8157*10^20 ≤ (quote pilot 31 32:ℝ) := by
    exact_mod_cast (show 8157*10^20 ≤ quote pilot 31 32 by decide +kernel)
  have um : (quote pilot 31 32:ℝ) ≤ 8159*10^20 := by
    exact_mod_cast (show quote pilot 31 32 ≤ 8159*10^20 by decide +kernel)
  have ut : (quote pilot 961 1024:ℝ) ≤ 70309*10^19 := by
    exact_mod_cast (show quote pilot 961 1024 ≤ 70309*10^19 by decide +kernel)
  norm_num at hm ht
  unfold trial
  exact ⟨by linarith only [hi,ui], by linarith only [hm.1,lm],
    by linarith only [hm.2,um], by linarith only [ht,ut]⟩

#print axioms surrogate_cap
#print axioms pilot_cap
end Response.SATModel.Field.Mesh
