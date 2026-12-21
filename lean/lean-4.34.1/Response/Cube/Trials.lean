module

public import Response.Cube.Endpoint
public import Response.Cube.Stopping
public import Response.Cube.Comparison
public import Mathlib.Tactic.FieldSimp
@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace Response.Cube

/-- The local witness at a trial includes its exact conditional activity
law, the two fresh root labels and the post-activation comparison. -/
def RootTrial (d : ℕ) (τ b a s : ℝ) : Prop :=
  ∃ (U : Finset (Edge d)) (P : Law (Edge d)) (W : Finset (Edge d))
    (C : Finset (Finset (Edge d))) (x r z : ℝ),
    Bits τ U P ∧ W ⊆ U ∧ W.card = 2 ∧ (∀ V ∈ C, V ⊆ U) ∧
    0 < P (negative C) ∧ contact τ C W ≤ 1/4 ∧ Comparison x (b^2) r z ∧
    r+z ≤ b^2/4 ∧ a = actual P C W ∧ s = a*x

theorem root_estimate {d : ℕ} {τ b a s : ℝ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (h : RootTrial d τ b a s) :
    (τ*b)^2 / 2 ≤ s ∧ s ≤ a ∧ a ≤ τ^2 := by
  obtain ⟨U,P,W,C,x,r,z,hp,hw,h2,hc,hg,hl,hy,he,rfl,rfl⟩ := h
  obtain ⟨l,u⟩ := trial_hazard hp ht hu W hw h2 C hc hg hl hy he
  have ha : 0 ≤ actual P C W := div_nonneg (law_nonneg hp ht hu _) hg.le
  exact ⟨l,mul_le_of_le_one_right ha (comparison_bounds hy).2.1,u⟩

variable {d : ℕ}
abbrev Region (d : ℕ) := Outcome d → Prop
def mass (S : Sampling d) (T : Region d) := S.E (fun ω => if T ω then 1 else 0)

theorem mass_nonneg (S : Sampling d) (T : Region d) : 0 ≤ mass S T := by
  unfold mass
  apply le_trans (map_zero S.E).symm.le
  apply S.mono
  intro ω
  change (0:ℝ) ≤ if T ω then 1 else 0
  split <;> norm_num

theorem mass_split (S : Sampling d) (T A : Region d) :
    mass S T = mass S (fun ω => T ω ∧ A ω) + mass S (fun ω => T ω ∧ ¬ A ω) := by
  unfold mass
  rw [← map_add]
  congr 1
  funext ω
  by_cases h : A ω <;> simp [h]

def loss (S : Sampling d) (F T : Region d) := mass S (fun ω => T ω ∧ F ω)

theorem loss_split (S : Sampling d) (F T A : Region d) :
    loss S F T = loss S F (fun ω => T ω ∧ A ω) + loss S F (fun ω => T ω ∧ ¬ A ω) := by
  unfold loss mass
  rw [← map_add]
  congr 1
  funext ω
  by_cases h : A ω <;> simp [h]

/-- F is the event to exclude. Refine each history by an arbitrary
observable partition, or take a paid trial. A positive certificate
excludes F pointwise. Both surviving histories must be covered. -/
inductive Search (S : Sampling d) (F : Region d) (τ b : ℝ) (N : ℕ) :
    ℕ → ℕ → Region d → Prop where
  | null n k T (h : mass S T = 0) : Search S F τ b N n k T
  | done k T : Search S F τ b N 0 k T
  | over n k T (h : N < k) : Search S F τ b N n k T
  | cut {n k T} (A : Region d)
      (yes : Search S F τ b N n k (fun ω => T ω ∧ A ω))
      (no : Search S F τ b N n k (fun ω => T ω ∧ ¬ A ω)) :
      Search S F τ b N n k T
  | step {n k T} (A B : Region d) (a s : ℝ) (h : RootTrial d τ b a s)
      (act : mass S (fun ω => T ω ∧ A ω) = mass S T * a)
      (win : mass S (fun ω => (T ω ∧ A ω) ∧ B ω) = mass S T * s)
      (exclude : ∀ ω, T ω → A ω → B ω → ¬F ω)
      (no : Search S F τ b N n k (fun ω => T ω ∧ ¬A ω))
      (failed : Search S F τ b N n (k+1) (fun ω => (T ω ∧ A ω) ∧ ¬B ω)) :
      Search S F τ b N (n+1) k T

private theorem trivial_loss (S : Sampling d) (F T : Region d) :
    loss S F T ≤ mass S T * 1 := by
  rw [mul_one]
  apply S.mono
  intro ω
  by_cases h : T ω <;> simp [h]
  split <;> norm_num

theorem extract {S : Sampling d} {F T : Region d} {τ b : ℝ} {N n k : ℕ}
    (ht : 0 ≤ τ) (hu : τ ≤ 1) (h : Search S F τ b N n k T) :
    ∃ z, Experiment ((τ*b)^2/2) (τ^2) N n k z ∧ loss S F T ≤ mass S T * z := by
  induction h with
  | null n k T he =>
    refine ⟨_,.success _ _,?_⟩
    have l := trivial_loss S F T
    rw [he] at l ⊢
    simpa using l
  | done k T => exact ⟨_,.done _,trivial_loss _ _ _⟩
  | over n k T hk => exact ⟨_,.over _ _ hk,trivial_loss _ _ _⟩
  | @cut n k T A _ _ iy ix =>
    obtain ⟨y,ey,ly⟩ := iy
    obtain ⟨x,ex,lx⟩ := ix
    let u := mass S (fun ω => T ω ∧ A ω)
    let v := mass S (fun ω => T ω ∧ ¬A ω)
    have eq : mass S T = u + v := mass_split S T A
    have hp : 0 ≤ u := mass_nonneg _ _
    have hq : 0 ≤ v := mass_nonneg _ _
    by_cases e : 0 < mass S T
    · have le : u / mass S T ≤ 1 := (div_le_one e).mpr (by linarith)
      refine ⟨_,.mix _ (div_nonneg hp e.le) le ey ex,?_⟩
      rw [loss_split S F T A]
      apply (add_le_add ly lx).trans
      change u*y + v*x ≤ _
      rw [show v = mass S T - u by linarith]
      exact le_of_eq (by field_simp)
    · refine ⟨_,ex,?_⟩
      have l := trivial_loss S F T
      rw [show mass S T = 0 by linarith] at l ⊢
      simpa using l
  | @step n k T A B a s h act win exclude _ _ ix iy =>
    obtain ⟨y,ey,ly⟩ := iy
    obtain ⟨x,ex,lx⟩ := ix
    obtain ⟨hs,ha,hq⟩ := root_estimate ht hu h
    refine ⟨_,.trial a s hs ha hq ex ey,?_⟩
    have z : loss S F (fun ω => (T ω ∧ A ω) ∧ B ω) = 0 := by
      unfold loss mass
      rw [← map_zero S.E]
      congr 1
      funext ω
      have ne : ¬ (((T ω ∧ A ω) ∧ B ω) ∧ F ω) :=
        fun he => exclude ω he.1.1.1 he.1.1.2 he.1.2 he.2
      simp [ne]
    have l := mass_split S T A
    have m := mass_split S (fun ω => T ω ∧ A ω) B
    rw [loss_split S F T A,loss_split S F (fun ω => T ω ∧ A ω) B,z,zero_add,add_comm]
    apply (add_le_add lx ly).trans
    rw [show mass S (fun ω => T ω ∧ ¬A ω) = mass S T * (1-a) by linarith,
      show mass S (fun ω => (T ω ∧ A ω) ∧ ¬B ω) = mass S T * (a-s) by linarith]
    exact le_of_eq (by ring)

def inactiveStar (x : Vertex d) (I : Finset (Fin d)) : Region d :=
  fun ω => ∀ i ∈ I, side x i ∉ ω.2

def tail (L : ℕ) (τ b : ℝ) :=
  Real.exp (-(L:ℝ)*((τ*b)^2/2)) + Real.exp (-(2*Real.log 2-1)*L*τ^2)

/-- A search only on the inactive star suffices for the unconditional
estimate that enters the terminal count. -/
theorem miss_bound {S : Sampling d} {x : Vertex d} {I : Finset (Fin d)}
    {τ b : ℝ} {N L : ℕ} (ht : 0 ≤ τ) (hu : τ ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hn : 2 * (L:ℝ) * τ^2 ≤ N)
    (h : Search S (miss x I) τ b N L 0 (inactiveStar x I)) :
    mass S (miss x I) ≤ tail L τ b := by
  obtain ⟨z,hz,le⟩ := extract ht hu h
  have t : (τ*b)^2/2 ≤ 1 := by
    have h1 : τ*b ≤ 1 := (mul_le_of_le_one_right ht hb').trans hu
    have h2 := pow_le_one₀ (mul_nonneg ht hb) h1 (n:=2)
    linarith
  have u : z ≤ tail L τ b :=
    exponential_bound (by positivity) t (by positivity) (pow_le_one₀ ht hu) hn hz
  have eq : loss S (miss x I) (inactiveStar x I) = mass S (miss x I) := by
    unfold loss
    congr 1
    funext ω
    exact propext ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  rw [eq] at le
  have l : mass S (inactiveStar x I) ≤ 1 := by
    rw [← S.unit]
    apply S.mono
    intro ω
    change (if inactiveStar x I ω then (1:ℝ) else 0) ≤ 1
    split <;> norm_num
  exact le.trans ((mul_le_mul_of_nonneg_left u (mass_nonneg _ _)).trans
    (mul_le_of_le_one_left (by unfold tail; positivity) l))

end Response.Cube
