module

public import Response.Regular.LawSubsequence
@[expose] public section

open Real Filter Topology Response.ER Response.ER.Profile
noncomputable section
namespace Response.Regular
variable {C : Type} [Fintype C]

def AlmostUnit (x : C → C → ℝ) (n : ℕ) :=
  (∀ i, |(∑ j, x i j)-1| ≤ 1/((n:ℝ)+1)) ∧
  (∀ j, |(∑ i, x i j)-1| ≤ 1/((n:ℝ)+1))

def MiddleCase (δ : ℝ) (x : C → C → ℝ) :=
  (∃ i j, δ ≤ x i j) ∧ (∃ i, ∀ j, x i j ≤ 1-δ)

omit [Fintype C] in
theorem unit_limit {f : ℕ → ℝ} {x : ℝ} {φ : ℕ → ℕ} (h : Tendsto f atTop (𝓝 x))
    (u : StrictMono φ) (b : ∀ n, |f n-1| ≤ 1/((φ n:ℝ)+1)) : x = 1 := by
  have s := le_of_tendsto_of_tendsto' ((h.sub_const 1).abs)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp u.tendsto_atTop) b
  exact sub_eq_zero.mp (abs_nonpos_iff.mp s)

theorem almost_unit_limit {p : ℕ → Probe.Law (C × C)} {q : Probe.Law (C × C)}
    (h : ∀ a, Tendsto (fun n => (p n).w a) atTop (𝓝 (q.w a))) {φ : ℕ → ℕ}
    (u : StrictMono φ) {k : ℝ} (hk : 0 ≤ k)
    (b : ∀ n, AlmostUnit (balancedMatrix k (p n)) (φ n)) :
    Overlap.Bistochastic (balancedMatrix k q) := by
  refine ⟨fun i j => mul_nonneg hk (q.nonneg (i,j)),?_,?_⟩
  · intro i
    exact unit_limit (tendsto_finsetSum _ (fun j _ => (h (i,j)).const_mul k)) u
      (fun n => (b n).1 i)
  · intro j
    exact unit_limit (tendsto_finsetSum _ (fun i _ => (h (i,j)).const_mul k)) u
      (fun n => (b n).2 j)

theorem middle_case_limit {x : ℕ → C → C → ℝ} {y : C → C → ℝ}
    (h : ∀ i j, Tendsto (fun n => x n i j) atTop (𝓝 (y i j)))
    {δ : ℝ} (b : ∀ n, MiddleCase δ (x n)) :
    MiddleCase δ y := by
  constructor
  · by_contra! bad
    have e : ∀ᶠ n in atTop, ∀ i j, x n i j < δ :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        (h i j).eventually (gt_mem_nhds (bad i j))
    obtain ⟨n,f⟩ := e.exists
    obtain ⟨i,j,r⟩ := (b n).1
    exact (f i j).not_ge r
  · by_contra! bad
    have e : ∀ᶠ n in atTop, ∀ i, ∃ j, 1-δ < x n i j := by
      apply eventually_all.mpr
      intro i
      obtain ⟨j,r⟩ := bad i
      exact ((h i j).eventually (lt_mem_nhds r)).mono fun n g => ⟨j,g⟩
    obtain ⟨n,f⟩ := e.exists
    obtain ⟨i,r⟩ := (b n).2
    obtain ⟨j,g⟩ := f i
    exact g.not_ge (r j)

end Response.Regular
