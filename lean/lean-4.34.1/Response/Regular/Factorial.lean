module

public import Response.Regular.Sieve
public import Response.Regular.Lower
@[expose] public section

open Filter
noncomputable section
namespace Response.Regular

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)] {l : Filter ℕ}

def FactorialLimits (w : (n : ℕ) → Ω n → ℝ) (X : (n : ℕ) → Ω n → I → ℕ)
    (r : I → ℝ) (l : Filter ℕ) : Prop :=
  ∀ (s : Finset I) (k : I → ℕ), Tendsto
    (fun n => ∑ ω, w n ω * ∏ i ∈ s, ((X n ω i).choose (k i) : ℝ))
    l (nhds (∏ i ∈ s, factMean (r i) (k i)))

omit [Fintype I] in
theorem joint_step (w : (n : ℕ) → Ω n → ℝ) (X : (n : ℕ) → Ω n → I → ℕ)
    (hw : ∀ n ω, 0 ≤ w n ω) (r : I → ℝ) (mom : FactorialLimits w X r l)
    (x : I → ℕ) (s : Finset I) :
    ∀ (t : Finset I), Disjoint s t → ∀ k : I → ℕ,
    Tendsto (fun n => ∑ ω, w n ω *
      (∏ i ∈ s, if X n ω i = x i then (1:ℝ) else 0) *
      ∏ i ∈ t, ((X n ω i).choose (k i) : ℝ)) l
      (nhds ((∏ i ∈ s, poissonAtom (r i) (x i)) *
        ∏ i ∈ t, factMean (r i) (k i))) := by
  induction s using Finset.induction_on with
  | empty => intro t _ k; simpa using mom t k
  | @insert i s his ih =>
    intro t dis k
    obtain ⟨hit, dst⟩ := Finset.disjoint_insert_left.mp dis
    let W := fun n (ω : Ω n) => w n ω *
      (∏ j ∈ s, if X n ω j = x j then (1:ℝ) else 0) *
      ∏ j ∈ t, ((X n ω j).choose (k j) : ℝ)
    let c := (∏ j ∈ s, poissonAtom (r j) (x j)) * ∏ j ∈ t, factMean (r j) (k j)
    have pos (n) (ω : Ω n) : 0 ≤ W n ω := by
      exact mul_nonneg (mul_nonneg (hw _ _) (Finset.prod_nonneg fun j _ =>
        by split <;> simp)) (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
    have step (b : ℕ) : Tendsto (fun n => ∑ ω, W n ω * (X n ω i).choose b)
        l (nhds (c * factMean (r i) b)) := by
      have h := ih (insert i t) (Finset.disjoint_insert_right.mpr ⟨his,dst⟩)
        (Function.update k i b)
      have erase (g : I → ℕ → ℝ) :
          (∏ j ∈ insert i t, g j (Function.update k i b j)) =
          g i b * ∏ j ∈ t, g j (k j) := by
        rw [Finset.prod_insert hit, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by
          rw [Function.update_of_ne (show j ≠ i from fun e => hit (e ▸ hj))]
      rw [erase (fun j a => factMean (r j) a)] at h
      unfold c
      rw [mul_assoc,mul_comm (∏ j ∈ t, factMean (r j) (k j))]
      refine h.congr fun n => Finset.sum_congr rfl fun ω _ => ?_
      rw [erase (fun j a => ((X n ω j).choose a : ℝ))]
      unfold W
      ring
    have h := point_from_factorials W (fun n ω => X n ω i) pos (r i) c step (x i)
    rw [Finset.prod_insert his,show poissonAtom (r i) (x i) *
          (∏ j ∈ s, poissonAtom (r j) (x j)) * (∏ j ∈ t, factMean (r j) (k j)) =
          c * poissonAtom (r i) (x i) by unfold c; ring]
    refine h.congr fun n => Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.prod_insert his]
    unfold W
    ring

theorem joint_points (w : (n : ℕ) → Ω n → ℝ) (X : (n : ℕ) → Ω n → I → ℕ)
    (hw : ∀ n ω, 0 ≤ w n ω) (r : I → ℝ) (mom : FactorialLimits w X r l)
    (x : I → ℕ) :
    Tendsto (fun n => cell (w n) (X n) x) l (nhds (atom r x)) := by
  have h := joint_step w X hw r mom x Finset.univ ∅ (by simp) (fun _ => 0)
  simp only [Finset.prod_empty, mul_one] at h
  refine h.congr fun n => Finset.sum_congr rfl fun ω _ => ?_
  by_cases eq : X n ω = x
  · simp [eq]
  · rw [ite_eq_right eq]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp eq
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]


open SimpleGraph Real

/-- Version of the positive-side implication taking raw mixed binomial
moments in place of joint point probabilities. -/
theorem regular_lower_of_factorials (d k : ℕ)
    (Y : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (X : (m n : ℕ) → SimpleGraph (Fin n) → Fin m → ℕ)
    (pos : ∀ n G, 0 ≤ Y n G)
    (sound : ∀ n G, G ∈ sample d n → Y n G ≠ 0 →
      ∃ M : Fin n → Fin n → Option (Fin k), Valid G M ∧ (residual G M).IsAcyclic)
    {r a : ℕ → ℝ} {V κ : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hk : 0 < κ) (ha : ∀ i, κ ≤ a i)
    (sum : HasSum (fun i => r i * (a i-1)^2) V)
    (base : ∀ m, FactorialLimits (uniform d) (X m) (firstN r m) (admissible d))
    (bias : ∀ m, FactorialLimits (fun n G => uniform d n G * Y n G) (X m)
      (fun i => firstN r m i*firstN a m i) (admissible d))
    (upper : ∀ u > exp V, ∀ᶠ n in admissible d, second (uniform d n) (Y n) < u) :
    Tendsto (cdf d k) (admissible d) (nhds 1) := by
  refine regular_lower d k Y X sound hr hk ha sum ?_ ?_ upper
  · exact fun m => joint_points _ _ (unif_nonneg d) _ (base m)
  · exact fun m => joint_points _ _ (fun n G => mul_nonneg (unif_nonneg d n G) (pos n G)) _
      (bias m)

end Response.Regular
