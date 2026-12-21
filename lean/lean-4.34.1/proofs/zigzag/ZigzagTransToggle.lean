module

public import ZigzagTransHazard
@[expose] public section

/-! A one-coordinate interpolation for a product avoidance law. The old
coordinate is fair. If r is the conditional probability of the removed
list, the likelihood ratio is exactly 1+tanh(t/2)*r/(1-r). -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {X I : Type} [DecidableEq X] {B : Finset X} {x : X} {o p : X → ℝ}

theorem update (hx : x ∈ B) (hn : ∀ y, 0 ≤ o y) (hp : ∀ y, 0 ≤ p y)
    (eq : ∀ y, y ≠ x → p y = o y) (fair : o x = 1) (P : Finset X → Prop) :
    (1 + p x) * oddsProbability B p P =
    2 * (p x * oddsProbability B o P +
      (1-p x) * oddsProbability B o (fun S => P S ∧ ¬ {x} ⊆ S)) := by
  have same (S : Finset X) (h : x ∉ S) : ∏ y ∈ S, p y = ∏ y ∈ S, o y :=
    prod_congr rfl fun y hy => eq y (by rintro rfl; contradiction)
  have edge (S : Finset X) (h : x ∈ S) : ∏ y ∈ S, p y = p x * ∏ y ∈ S, o y := by
    rw [← mul_prod_erase S p h,same (S.erase x) (notMem_erase _ _),
      ← mul_prod_erase S o h,fair,one_mul]
  have norm : (1 + p x)*oddsNormaliser B o = 2*oddsNormaliser B p := by
    unfold oddsNormaliser
    rw [← mul_prod_erase B _ hx,← mul_prod_erase B (fun y => 1+p y) hx,fair]
    have a := prod_congr (s₁ := B.erase x) (s₂ := B.erase x) (f := fun y => 1+p y)
      (g := fun y => 1+o y) rfl (fun y hy => by rw [eq y (mem_erase.mp hy).1])
    rw [a]
    ring
  have pos : 0 < oddsNormaliser B o := prod_pos fun y _ => by linarith [hn y]
  have pos' : 0 < oddsNormaliser B p := prod_pos fun y _ => by linarith [hp y]
  have a : oddsSum B p (fun S => if P S then 1 else 0) =
      p x * oddsSum B o (fun S => if P S then 1 else 0) +
      (1-p x) * oddsSum B o (fun S => @ite ℝ (P S ∧ ¬ {x} ⊆ S) (Classical.propDecidable _) 1 0) := by
    unfold oddsSum
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : x ∈ S
    · simp [h,edge S h]
    simp only [same S h,singleton_subset_iff,h,not_false_eq_true,and_true]
    ring
  unfold oddsProbability
  rw [a,← mul_div_assoc (p x),← mul_div_assoc (1-p x),← add_div]
  have algebra (z : ℝ) : (1+p x)*(z/oddsNormaliser B p)=2*(z/oddsNormaliser B o) := by
    field_simp
    linear_combination z * norm
  exact algebra _

def away (s : I → Finset X) (T : Finset I) (x : X) := T.filter fun i => x ∉ s i

theorem away_mass (hx : x ∈ B) (hn : ∀ y, 0 ≤ o y) (fair : o x = 1)
    (s : I → Finset X) (T : Finset I) :
    oddsProbability B o (fun S => cubeAvoid s T S ∧ ¬ {x} ⊆ S) =
      surv B o s (away s T x) / 2 := by
  have hh (S : Finset X) : cubeAvoid s T S ∧ ¬ {x} ⊆ S ↔
      cubeAvoid s (away s T x) S ∧ ¬ {x} ⊆ S := by
    refine ⟨fun h => ⟨fun i hi => h.1 i (mem_filter.mp hi).1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    exact fun i hi sub => h.1 i (mem_filter.mpr ⟨hi,fun he =>
      h.2 (singleton_subset_iff.mpr (sub he))⟩) sub
  have sub := singleton_subset_iff.mpr hx
  rw [oddsProbability_congr _ _ (fun S _ => hh S),oddsProbability_sub_event,
    oddsProbability_congr B o (P := fun S => cubeAvoid s (away s T x) S ∧ {x} ⊆ S)
      (fun _ _ => and_comm),cubeAvoid_independent B {x} o s (away s T x) sub hn
      (fun i hi => disjoint_singleton_right.mpr (mem_filter.mp hi).2),
    oddsProbability_monomial _ _ _ sub hn,prod_singleton,fair,surv]
  ring

theorem updated_survival (hx : x ∈ B) (hn : ∀ y, 0 ≤ o y) (hp : ∀ y, 0 ≤ p y)
    (eq : ∀ y, y ≠ x → p y = o y) (fair : o x = 1)
    (s : I → Finset X) (T : Finset I) :
    (1 + p x) * surv B p s T =
      2 * p x * surv B o s T + (1-p x) * surv B o s (away s T x) := by
  have h := update hx hn hp eq fair (cubeAvoid s T)
  rw [away_mass hx hn fair] at h
  unfold surv at *
  linarith only [h]
#print axioms updated_survival

end Response.Zigzag.Replica.FibreRepair.Transition
end
