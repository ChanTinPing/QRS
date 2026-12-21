module

public import ZigzagProfileCount
public import ZigzagProfileAssembly
@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {n b m k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

theorem removal (hm : 10000*m*(b+1) ≤ n) (hk : narrow n b k)
    (hh : (batch G b m q).Nonempty) (h : Dimensions n b k q) :
    Removal n b k q.1 q.2 (sites n b q) (colors k q) := by
  obtain ⟨P,hp⟩ := hh
  have he := (mem_menu (mem_batch.mp hp).1).2.2
  have hs : 20*q.1*b ≤ n := by rw [← (mem_batch.mp hp).2];exact he.2.1
  have ht : 10000*q.2*(b+1) ≤ n := by
    rw [← (mem_batch.mp hp).2]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he.2.2.2.1)).trans hm
  refine ⟨hk.1,h.positive,h.fit,?_,hs,ht⟩
  unfold sites remnant
  rw [mul_assoc] at ht hs
  omega

theorem batch_margin (h : Dimensions n b k q) (hw : LargeType G b m k w q)
    (hr : roomy b (colors k q))
    (hf : Shape b (sites n b q) (colors k q) (saddle n b k q) f) :
    w - 2*log k - b*penalty b (colors k q) ≤
      log ((batch G b m q).card:ℝ) + logMass b (sites n b q) f := by
  have hk : 0 < k := by have := h.fit;have := h.positive;omega
  have hl := log_le_log (by positivity) hw.2
  have ha := card_pos.mpr hw.1
  rw [h.mass,log_div (exp_pos _).ne' (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,log_exp] at hl
  norm_num at hl
  linarith only [hl,shape_mass h.big h.positive h.nonempty hf
    (ready h.big h.lower h.upper hr).1]

theorem profile_margin (h : Dimensions n b k q) (hw : LargeType G b m k w q)
    (hr : roomy b (colors k q))
    (hf : Shape b (sites n b q) (colors k q) (saddle n b k q) f)
    (hc : ((count b G:ℝ)+count (b+1) G) * exp (-0.14*b) ≤ 0.0002*n)
    (hd : Removal n b k q.1 q.2 (sites n b q) (colors k q))
    (hl : 2*log k + b*penalty b (colors k q) ≤ w/2) (hp : 0 ≤ w) :
    -0.008*(sites n b q:ℝ) ≤ logMass b (sites n b q) f ∧
    w/2 ≤ log ((batch G b m q).card:ℝ) + logMass b (sites n b q) f := by
  have hs := selection_cost hw.1 hd hc
  have he := batch_margin h hw hr hf
  constructor <;> linarith only [hl,hp,he,hs,Nat.cast_nonneg (α:=ℝ) (sites n b q)]

#print axioms profile_margin
end Response.Zigzag.Replica.Profile
