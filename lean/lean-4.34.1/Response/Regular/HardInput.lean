module

public import Response.Regular.WeightedHits
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ} {p : ℝ}
variable {ν : TwoWords C d → ℝ} {H : Labels C → Labels C → ℝ}

theorem input_sum (law : PortLaw ν wordPorts H) (a : Labels C) (i : Option C) :
    (∑ x, ν x * inputHits a x x.1.val i) = ((d+1:ℕ):ℝ)*(∑ j, H a (i,j)) ∧
    (∑ x, ν x * inputHits a x x.2.val i) = ((d+1:ℕ):ℝ)*(∑ j, H a (j,i)) := by
  have g (f : Labels C → ℝ) := law (fun c b => if c=a then f b else 0)
  have w (f : Labels C → ℝ) :
      (∑ c, ∑ b, H c b * (if c=a then f b else 0)) = ∑ b, H a b * f b := by
    rw [Finset.sum_comm]
    simp
  have r := g (fun b => if b.1 = i then 1 else 0)
  have s := g (fun b => if b.2 = i then 1 else 0)
  rw [w] at r s
  conv_rhs at r => rw [Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs at s => rw [Fintype.sum_prod_type]
  constructor
  · exact r.trans (by simp)
  · exact s.trans (by simp)

def HardInputBound (C : Type*) [Fintype C] [DecidableEq C] (d : ℕ) (p : ℝ) : Prop :=
  ∀ (ν : TwoWords C d → ℝ) (H : Labels C → Labels C → ℝ),
    PortLaw ν wordPorts H → (∀ x, 0 ≤ ν x) → Coupling p ν →
    ∀ a : Labels C, hardPair a = true →
    1/(Fintype.card C:ℝ)^40 ≤ out H a →
    ∀ i : Option C, (∑ j, H a (i,j)) ≤ 129/(Fintype.card C:ℝ) * out H a ∧
                   (∑ j, H a (j,i)) ≤ 129/(Fintype.card C:ℝ) * out H a

theorem hard_input_bound {k : ℕ} (card : Fintype.card C = k)
    (hk : 5 ≤ (k:ℝ)) (l : 4 ≤ log k)
    (hp : 0 ≤ p) (small : k*p ≤ 1) (soft : 1-k*p ≤ 2/k)
    (den : 1/(2*k:ℝ) ≤ Z p k (d+1))
    (low : k*log k ≤ ((d+1:ℕ):ℝ)) (high : ((d+1:ℕ):ℝ) ≤ 3*k*log k) :
    HardInputBound C d p := by
  subst k
  intro ν H law pos c a hard row i
  have h : 0 < (Fintype.card C:ℝ) := by linarith
  have n : 0 < ((d+1:ℕ):ℝ) := by positivity
  have hd : 4*(Fintype.card C:ℝ) ≤ ((d+1:ℕ):ℝ) := by nlinarith only [low,h,l]
  have mass : plantedLetter C p i ≤ 2/(Fintype.card C:ℝ) := by
    cases i
    · exact soft
    · change p ≤ _
      rw [le_div_iff₀ h]
      linarith only [small]
  have m := (good_hit_moment hp small (lt_of_lt_of_le (by positivity) den) i).trans
    (hit_power hk n.le mass den high)
  obtain ⟨u,v⟩ := c (fun x => exp (hits i x.val))
  obtain ⟨w,z⟩ := input_sum law a i
  constructor
  · exact le_of_mul_le_mul_left (w.symm.trans_le
      (weighted_hits law pos hard (fun x => x.1.val) i h hd low (u.trans_le m) row)) n
  · exact le_of_mul_le_mul_left (z.symm.trans_le
      (weighted_hits law pos hard (fun x => x.2.val) i h hd low (v.trans_le m) row)) n

end Response.Regular
