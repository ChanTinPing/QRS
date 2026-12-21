module

public import ZigzagTransResponse
@[expose] public section

/-! The fair-to-tilted log likelihood difference in terms of the
total single-list and joint-neighbor errors, with no volume loss. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {X I : Type} [DecidableEq X] {B : Finset X} {x : X} {o p : X → ℝ}

omit [DecidableEq X] in
theorem union_lower (hn : ∀ y, 0 ≤ o y) (B : Finset X) (s : I → Finset X) (D A : Finset I) :
    surv B o s D * (1-∑ i ∈ A, cubeMarginal B o s i) ≤ surv B o s (A ∪ D) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have md := surv_anti hn B s (show D ⊆ A ∪ D from subset_union_right)
    rw [sum_insert hi,insert_union]
    have nn : 0 ≤ cubeMarginal B o s i := oddsProbability_nonneg _ _ hn _
    exact le_trans (by linarith only [ih,mul_le_mul_of_nonneg_right md nn])
      (lower_step hn B s (A ∪ D) i)

def through (s : I → Finset X) (T : Finset I) (x : X) := T.filter fun i => x ∈ s i

theorem single_tilt (hx : x ∈ B) (hn : ∀ y, 0 ≤ o y) (hp : ∀ y, 0 ≤ p y)
    (eq : ∀ y, y ≠ x → p y = o y) (fair : o x = 1)
    (s : I → Finset X) (T R : Finset I) (sub : ∀ i, s i ⊆ B) (clean : R ⊆ through s T x)
    {t κ δ ε : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (ex : p x = exp (-t))
    (hk : 0 ≤ κ) (small : κ ≤ 1/2) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (pos : 0 < surv B o s T)
    (hi : ∑ i ∈ through s T x, cubeMarginal B o s i ≤ κ + ε)
    (lo : ∑ i ∈ R, (damage B o s T i - cubeMarginal B o s i) ≤ δ - κ) :
    |log (surv B p s T) - log (surv B o s T) - t*κ/2| ≤
      t*(3*(δ+2*κ^2+3*ε)+2*t*κ) := by
  let d := surv B o s T
  let D := surv B o s (away s T x)
  have mn : d ≤ D := surv_anti hn B s (filter_subset _ _)
  have dpos := pos.trans_le mn
  have half : D/2 ≤ d := by
    rw [← away_mass hx hn fair]
    exact oddsProbability_mono _ _ hn (fun _ _ h => h.1)
  have hi' : D*(1-(κ+ε)) ≤ d := by
    have h := union_lower hn B s (away s T x) (through s T x)
    rw [show through s T x ∪ away s T x = T by
      ext; simp only [through,away,mem_union,mem_filter]; tauto] at h
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hi _) dpos.le).trans h
  have lo' : d ≤ D * exp (δ-κ) := by
    have u : R ∪ away s T x ⊆ T :=
      union_subset (clean.trans (filter_subset _ _)) (filter_subset _ _)
    have dis : Disjoint R (away s T x) :=
      disjoint_left.mpr fun _ hr ha => (mem_filter.mp ha).2 (mem_filter.mp (clean hr)).2
    exact (surv_anti hn B s u).trans ((upper hn sub dis u).trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr lo) dpos.le))
  have err := response_bound pos half mn hk small hd he lo' hi'
  let a := D/d-1
  have ha : 0 ≤ a := sub_nonneg.mpr ((one_le_div pos).mpr mn)
  have ha' : a ≤ 1 := by
    have h : D/d ≤ 2 := (div_le_iff₀ pos).mpr (by linarith)
    linarith only [show a = D/d-1 from rfl,h]
  have id : surv B p s T = d * (1+bias t*a) := by
    have h := updated_survival hx hn hp eq fair s T
    rw [ex] at h
    change (1 + exp (-t)) * surv B p s T = 2 * exp (-t) * d + (1-exp (-t)) * D at h
    unfold bias a
    have dp : 0 < d := pos
    field_simp
    linarith only [h]
  have ps := (bias_bounds ht).1
  rw [id,log_mul pos.ne' (by positivity),add_sub_cancel_left]
  exact single_log ht ht' ha ha' err hk
#print axioms single_tilt

end Response.Zigzag.Replica.FibreRepair.Transition
end
