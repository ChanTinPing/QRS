module

public import ZigzagTransStep
public import ZigzagOrderedHazards
@[expose] public section

/-! Telescope the finite product tilt. Each coordinate is charged
exactly once, including its local overlap error. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {X I : Type} [DecidableEq X] {B : Finset X} {t : X → ℝ}

def odds (t : X → ℝ) (x : X) := exp (-(t x))

def patch (t : X → ℝ) (A : Finset X) (x : X) := if x ∈ A then t x else 0

def toll (κ t δ ε : ℝ) := t*(3*(δ+2*κ^2+3*ε)+2*t*κ)

omit [DecidableEq X] in
theorem change_odds {p q : X → ℝ} (h : ∀ x ∈ B, p x = q x) (s : I → Finset X) (T : Finset I) :
    surv B p s T = surv B q s T := by
  unfold surv oddsProbability oddsSum oddsNormaliser
  have den : (∏ x ∈ B, (1+p x)) = ∏ x ∈ B, (1+q x) :=
    prod_congr rfl fun x hx => by rw [h x hx]
  rw [den]
  congr 1
  exact sum_congr rfl fun S hS => by
    rw [prod_congr (s₁ := S) (s₂ := S) rfl (fun x hx => h x (mem_powerset.mp hS hx))]

theorem all_tilt (s : I → Finset X) (T : Finset I) (R : X → Finset I)
    (sub : ∀ i, s i ⊆ B) (nz : ∀ i ∈ T, (s i).Nonempty)
    (clean : ∀ x ∈ B, R x ⊆ through s T x)
    {κ : ℝ} {δ ε : X → ℝ} (ht : ∀ x, 0 ≤ t x) (ht' : ∀ x, t x ≤ 1)
    (hk : 0 ≤ κ) (small : κ ≤ 1/2)
    (hd : ∀ x ∈ B, 0 ≤ δ x) (he : ∀ x ∈ B, 0 ≤ ε x)
    (hi : ∀ (u : X → ℝ), (∀ y, 0 ≤ u y) → (∀ y, u y ≤ t y) →
      ∀ x ∈ B, ∑ i ∈ through s T x, cubeMarginal B (odds u) s i ≤ κ + ε x)
    (lo : ∀ (u : X → ℝ), (∀ y, 0 ≤ u y) → (∀ y, u y ≤ t y) →
      ∀ x ∈ B, ∑ i ∈ R x, (damage B (odds u) s T i - cubeMarginal B (odds u) s i) ≤ δ x - κ) :
    |log (surv B (odds t) s T) - log (surv B (odds (fun _ => 0)) s T) -
      ∑ x ∈ B, t x*κ/2| ≤ ∑ x ∈ B, toll κ (t x) (δ x) (ε x) := by
  let d (A : Finset X) := log (surv B (odds (patch t A)) s T)
  have claim (A : Finset X) (hA : A ⊆ B) :
      |d A-d ∅-∑ y ∈ A, t y*κ/2| ≤ ∑ y ∈ A, toll κ (t y) (δ y) (ε y) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih =>
      have hB := hA (mem_insert_self x A)
      have nn (A : Finset X) (y : X) : 0 ≤ odds (patch t A) y := (exp_pos _).le
      have ha (y) : 0 ≤ patch t A y := by unfold patch; split <;> first | exact ht _ | exact le_rfl
      have hb (y) : patch t A y ≤ t y := by unfold patch; split <;> first | exact ht _ | exact le_rfl
      have h : |d (insert x A)-d A-t x*κ/2| ≤ toll κ (t x) (δ x) (ε x) := by
        apply single_tilt hB (nn A) (nn (insert x A)) _ _ s T (R x) sub (clean x hB)
          (ht x) (ht' x) _ hk small (hd x hB) (he x hB)
          (oddsProbability_avoid_positive _ _ (nn A) _ _ nz) (hi _ ha hb x hB) (lo _ ha hb x hB)
        · exact fun y hy => by simp [odds,patch,hy]
        · simp [odds,patch,hx]
        simp [odds,patch]
      rw [sum_insert hx,sum_insert hx,show d (insert x A)-d ∅-(t x*κ/2+∑ y ∈ A, t y*κ/2) =
        (d (insert x A)-d A-t x*κ/2)+(d A-d ∅-∑ y ∈ A, t y*κ/2) by ring]
      exact (abs_add_le ..).trans (add_le_add h (ih ((subset_insert x A).trans hA)))
  have e : surv B (odds t) s T = surv B (odds (patch t B)) s T :=
    change_odds (fun _ h => by simp [odds,patch,h]) _ _
  rw [e,show (fun _ : X => (0:ℝ)) = patch t ∅ by funext; simp [patch]]
  exact claim B Subset.rfl
#print axioms all_tilt

end Response.Zigzag.Replica.FibreRepair.Transition
end
