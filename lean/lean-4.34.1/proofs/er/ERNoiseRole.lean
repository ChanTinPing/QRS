module

public import ERNoiseWalk
public import ERPrefixPrice
@[expose] public section

/-! Conditional on the entire enlarged list of words, averaging the
unobserved role gives the empirical inventory divided by the number
of macros. The stock band bounds all oriented coordinates at once. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open scoped Classical Topology

variable {d : ℝ} {k n l : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

def roleList (x : Input l A k (n+1)) (j : Fin (n+1)) := List.ofFn (starTags (x j).2)

omit [Fintype A] in
theorem role_gives (x : Z l × Tape l A k) (a : A) :
    (singleCounts (starTags x.2) a : ℝ) = gives a x := by
  rw [singleCounts,Fintype.card_subtype,card_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  unfold gives
  rw [← Equiv.sum_comp (portLayout l).symm]
  rfl

omit [Fintype A] in
theorem role_centre (x : Input l A k (n+1)) (a : A) :
    Observation.centre (uniform (Fin (n+1))) (roleList x) a =
      ((Pairing.blank rev (labels x)).stock a : ℝ)/((n:ℝ)+1) := by
  rw [labels_sum,Observation.centre,avg]
  simp only [roleList,← Noise.count_vector,role_gives,Probe.uniform,Fintype.card_fin,
    Nat.cast_add,Nat.cast_one,← mul_sum,volume]
  ring

theorem role_drift {x : Input l A k (n+1)} {r : ℝ} (good : stockOK hd π rev r x) :
    (∑ a, |Observation.centre (uniform (Fin (n+1))) (roleList x) a -
      ((2*B l:ℕ):ℝ)*(marginal hd π).w a|) ≤
      (Fintype.card A:ℝ)*(r/((n:ℝ)+1)) := by
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun a _ => ?_
  have h := good a
  push_cast at h ⊢
  have eq (z p : ℝ) : z / ((n:ℝ)+1) - 2*B l*p =
      (z - 2*(((n:ℝ)+1)*B l)*p) / ((n:ℝ)+1) := by
    field_simp
  rw [role_centre rev,eq,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms role_drift
end Response.ERLower.Macro
