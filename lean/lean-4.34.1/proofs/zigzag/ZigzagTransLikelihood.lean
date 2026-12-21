module

public import ZigzagTransExpansion
@[expose] public section

/-! A finite, pointwise upper and lower likelihood bound. It
applies to a pair by taking the union of its internal edges, and
the sum of its two tilt fields. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


variable {G : Graph n} {t : EdgeField n} {c : ℕ} {U : Finset (Block n)}

structure Small (t : EdgeField n) (r : ℝ) : Prop where
  hr : 0 ≤ r
  nn : ∀ e, 0 ≤ t e
  lim : ∀ e, t e ≤ r
  small : r ≤ 1
  bound : r ≤ (n:ℝ)^(-(0.95:ℝ))

def upperExponent (Y : Finset (Label n (c+1))) (U : Finset (Block n)) (E : ER.Edges n) (t : EdgeField n) (r : ℝ) :=
  let F := E \ Zigzag.holes Y
  exponent Y E t + fieldError Y E t + noForcePay Y F -
    (savingFloor Y F r 2 + starCredit Y U F r)

def lowerExponent (Y : Finset (Label n (c+1))) (U : Finset (Block n)) (E : ER.Edges n) (t : EdgeField n) (r : ℝ) :=
  let F := E \ Zigzag.holes Y
  exponent Y E t - fieldError Y E t + savingFloor Y F r 1 - forcedPay Y U F

theorem without_holes (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :
    avoid Y (E \ Zigzag.holes Y) t = avoid Y E t := by
  have e : (E \ Zigzag.holes Y) ∪ Zigzag.holes Y = E ∪ Zigzag.holes Y := by
    ext; simp only [mem_union,mem_sdiff]; tauto
  rw [avoid,avoid,e]

theorem fibre_pos (G : Graph n) (b : ℕ) : (0:ℝ) < (fibre (seen G b)).card := by
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨G,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

theorem band {r : ℝ} (ok : G ∉ tiltExceptional n b) (sub : E ⊆ ER.pairs n) (h : Small t r) :
    let Y := seen G b
    (fibre Y).card * exp (exponent Y E t - fieldError Y E t) ≤ unforcedMass Y E t ∧
    unforcedMass Y E t ≤ (fibre Y).card * exp (exponent Y E t + fieldError Y E t) := by
  intro Y
  have err := mass_expansion ok sub h.nn (fun e => (h.lim e).trans h.bound)
    (fun e => (h.lim e).trans h.small)
  obtain ⟨a,b'⟩ := abs_le.mp err
  have p : (0:ℝ) < (fibre Y).card := fibre_pos _ _
  have u : 0 < unforcedMass Y E t := unforced_pos _ _ _ _
  constructor
  · rw [← log_le_log_iff (mul_pos p (exp_pos _)) u,log_mul p.ne' (exp_pos _).ne',log_exp]
    linarith only [a]
  rw [← log_le_log_iff u (mul_pos p (exp_pos _)),log_mul p.ne' (exp_pos _).ne',log_exp]
  linarith only [b']

theorem likelihood_upper {r : ℝ} (ok : G ∉ tiltExceptional n (c+1)) (hn : c+1 ≤ n)
    (sub : E ⊆ ER.pairs n) (h : Small t r) (p : Pack U (E \ Zigzag.holes (seen G (c+1))) c) :
    let Z := seen G (c+1)
    norm Z E (drift t) ≤ (fibre Z).card * exp (upperExponent Z U E t r) := by
  intro Z
  have hl := ratio_upper (G := G) p hn (sdiff_subset.trans sub) h.hr h.nn h.lim
  dsimp only at hl
  rw [without_holes] at hl
  refine (norm_upper sub hl).trans ((mul_le_mul_of_nonneg_right (band ok sub h).2
    (exp_pos _).le).trans_eq ?_)
  rw [mul_assoc,← exp_add]
  unfold upperExponent
  dsimp only
  rw [← add_sub_assoc]

theorem likelihood_lower {r : ℝ} (ok : G ∉ tiltExceptional n (c+1))
    (sub : E ⊆ ER.pairs n) (h : Small t r) (p : Pack U (E \ Zigzag.holes (seen G (c+1))) c)
    (he : extraCost (seen G (c+1)) U (E \ Zigzag.holes (seen G (c+1))) < 1) :
    let Z := seen G (c+1)
    (fibre Z).card * exp (lowerExponent Z U E t r) ≤ norm Z E (drift t) := by
  intro Z
  have hl := ratio_lower p he h.hr h.nn h.lim
  rw [without_holes] at hl
  refine le_trans ?_ (norm_lower sub hl)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (band ok sub h).1 (exp_pos _).le)
  rw [mul_assoc,← exp_add]
  unfold lowerExponent
  dsimp only
  rw [← add_sub_assoc]
#print axioms likelihood_upper
#print axioms likelihood_lower

end Response.Zigzag.Replica.FibreRepair.Transition
end
