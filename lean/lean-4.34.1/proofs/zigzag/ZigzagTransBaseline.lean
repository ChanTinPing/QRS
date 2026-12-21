module

public import ZigzagTransRatio
public import ZigzagTransTiltWindow
@[expose] public section

/-! Combine the exact fibre likelihood, the centered edge product
and the field perturbation. The base mass is the actual size of the
fibre, independent of all the tilted coordinates. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}



def blank (n : ℕ) : EdgeField n := fun _ => 0

def unforcedMass (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :=
  (Fintype.card (Graph n):ℝ) * centeredFieldMass (E ∪ Zigzag.holes Y) t * avoid Y ∅ t

theorem centered_pos (E : ER.Edges n) (t : EdgeField n) : 0 < centeredFieldMass E t := by
  have p : 0 < fieldNormaliser E t := prod_pos fun _ _ => by positivity
  unfold centeredFieldMass
  positivity

theorem avoid_pos (G : Graph n) (b : ℕ) (t : EdgeField n) : 0 < avoid (seen G b) ∅ t := by
  rw [avoid,empty_union]
  exact oddsProbability_avoid_positive _ _ (fun _ => (exp_pos _).le) _ _ (observed_nz G b)

theorem unforced_pos (G : Graph n) (b : ℕ) (E : ER.Edges n) (t : EdgeField n) :
    0 < unforcedMass (seen G b) E t :=
  mul_pos (mul_pos (by positivity) (centered_pos _ _)) (avoid_pos _ _ _)

theorem unforced_eq (Y : Finset (Label n b)) :
    unforcedMass Y ∅ (blank n) = (fibre Y).card := by
  rw [unforcedMass,← norm_eq Y (empty_subset _)]
  simp only [norm,raw,disjoint_empty_right,and_true,drift,blank,sum_const_zero,neg_zero,zero_div,
    exp_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem norm_upper {t : EdgeField n} {z : ℝ} (sub : E ⊆ ER.pairs n)
    (up : avoid Y E t ≤ avoid Y ∅ t * exp z) :
    norm Y E (drift t) ≤ unforcedMass Y E t * exp z := by
  rw [norm_eq Y sub,unforcedMass,mul_assoc _ (avoid _ _ _)]
  exact mul_le_mul_of_nonneg_left up (mul_nonneg (Nat.cast_nonneg _) (centered_pos _ _).le)

theorem norm_lower {t : EdgeField n} {z : ℝ} (sub : E ⊆ ER.pairs n)
    (lo : avoid Y ∅ t * exp z ≤ avoid Y E t) :
    unforcedMass Y E t * exp z ≤ norm Y E (drift t) := by
  rw [norm_eq Y sub,unforcedMass,mul_assoc _ (avoid _ _ _)]
  exact mul_le_mul_of_nonneg_left lo (mul_nonneg (Nat.cast_nonneg _) (centered_pos _ _).le)

def exponent (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :=
  -((E \ Zigzag.holes Y).card:ℝ)*log 2 - (∑ e ∈ E ∪ Zigzag.holes Y, t e)/2 +
    (∑ e ∈ ER.pairs n, (t e)^2/8) +
    (∑ e ∈ ER.pairs n, t e)*Uniform.intensity n b/2

def fieldError (Y : Finset (Label n b)) (E : ER.Edges n) (t : EdgeField n) :=
  (∑ e ∈ ER.pairs n \ (E ∪ Zigzag.holes Y), (t e)^4) +
    (∑ e ∈ E ∪ Zigzag.holes Y, (t e)^2/8) + (n:ℝ)^(-(0.2:ℝ))

theorem centered_blank (H : ER.Edges n) (hh : H ⊆ ER.pairs n) :
    log (centeredFieldMass H (blank n)) = -(H.card:ℝ)*log 2 := by
  rw [centeredFieldMass_log _ _ hh]
  simp [blank,centeredEdgeFactor]
#print axioms unforced_eq

end Response.Zigzag.Replica.FibreRepair.Transition
end
