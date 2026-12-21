module

public import Response.Cube.Cavity
@[expose] public section

noncomputable section
open Filter Finset
namespace Response.Cube

def workTail (C : ℕ) (γ : ℝ) (d : ℕ) : ℝ :=
  C * (2 + d * (windowTime γ d)^3)^C / work (base d)

theorem polynomial_tail {C : ℕ} {γ : ℝ} (hp : 0 < γ) (slow : C*γ ≤ 1/1000) :
    ∀ᶠ d in atTop, workTail C γ d ≤ 1/(base d)^6 := by
  filter_upwards [base_tends.eventually (eventually_ge_atTop 32),
    base_tends.eventually (eventually_ge_atTop ((C:ℝ)*3^C)),
    eventually_gt_atTop 1] with d hx hc hd
  have p : 1 < (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ) := by linarith
  have h : 1 ≤ base d := by linarith
  have pos : 0 < base d := by linarith
  have bl : (base d)^30 ≤ (work (base d):ℝ) := Nat.le_ceil _
  have tw := time_pos γ d
  let y := (d:ℝ)*(windowTime γ d)^3
  have y0 : 0 < y := by unfold y; positivity
  have log : Real.log y = γ*Real.log d := time_log γ hd'
  have y1 : 1 ≤ y := by
    rw [← Real.log_nonneg_iff y0,log]
    exact mul_nonneg hp.le (Real.log_pos p).le
  have yc : y^C ≤ (base d)^3 := by
    unfold base
    rw [← Real.exp_natCast_mul,← Real.exp_log (pow_pos y0 C),Real.log_pow,log,Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right slow (Real.log_pos p).le]
  have ell : (C:ℝ) * (2+y)^C ≤ (base d)^24 := by
    calc
      _ ≤ (C:ℝ)*(3*y)^C := by gcongr; linarith
      _ = (C:ℝ)*3^C*y^C := by rw [mul_pow,mul_assoc]
      _ ≤ base d * (base d)^3 := by gcongr
      _ = (base d)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ h (by decide)
  unfold workTail
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) bl) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right ell (by positivity : 0 ≤ base d ^ 6)).trans
    (by rw [← pow_add]; exact bl)

theorem prefix_mono {d B : ℕ} {S : Sampling d} {τ b q q' : ℝ}
    (h : PrefixPaths S τ b q B) (le : q ≤ q') : PrefixPaths S τ b q' B := by
  intro W h1 h2
  obtain ⟨t,ok,e,u,log,v⟩ := h W h1 h2
  exact ⟨t,ok,e,u.trans le,log,v⟩

theorem star_mono {d B H : ℕ} {S : Sampling d} {o : Vertex d} {I : Finset (Fin d)}
    {τ b q q' : ℝ} (h : StarPaths S o I τ b q B H) (le : q ≤ q') :
    StarPaths S o I τ b q' B H := by
  intro T K Q good pos i hi j hj ne fresh hk ci cj
  obtain ⟨t,ok,e,u,log,v⟩ := h T K Q good pos i hi j hj ne fresh hk ci cj
  exact ⟨t,ok,e,u.trans le,log,v⟩

def sampling (γ : ℝ) (hg : γ ≤ 1/1000) (d : ℕ) :=
  clockSampling d (windowTime γ d) (time_pos γ d).le (time_small hg d).2

def conditionalRoot (R : ℕ → ℝ → ℝ) (γ : ℝ) (d : ℕ) :=
  R d (windowTime γ d) / windowTime γ d

/-- It suffices to realize the two types of bounded queries using the
regular tree guarded by a polynomial work estimate. This result does
not supply the query-tree construction. -/
theorem from_cavity {C : ℕ} {γ : ℝ} (hp : 0 < γ) (hg : γ ≤ 1/1000)
    (slow : C*γ ≤ 1/1000) (A R : ℕ → ℝ → ℝ)
    (cavity : ∀ᶠ d in atTop, Cavity d (windowTime γ d) (A d) (R d))
    (early : ∀ᶠ d in atTop, PrefixPaths (sampling γ hg d) (windowTime γ d)
      (conditionalRoot R γ d) (workTail C γ d) (work (base d)))
    (pairs : ∀ K : ℝ, 1 ≤ K → ∀ᶠ d in atTop, ∀ x, ∀ I ∈ candidates d (star K d),
      StarPaths (sampling γ hg d) x I (windowTime γ d) (conditionalRoot R γ d)
        (workTail C γ d) (work (base d)) (threshold (base d))) :
    JohnsonPinto := by
  apply from_logged_trees (c:=γ/56) (C:=2) (by positivity) (by norm_num)
    (windowTime γ) (conditionalRoot R γ) (time_pos γ) (fun d => (time_small hg d).2)
  · filter_upwards [cavity,eventually_ge_atTop 4,
      base_tends.eventually (eventually_ge_atTop 32)] with d h hd hx
    exact h.scale_at_window hp hg hd hx
  · filter_upwards [early,polynomial_tail hp slow] with d h u
    exact prefix_mono h u
  · intro K hk
    filter_upwards [pairs K hk,polynomial_tail hp slow] with d h u
    exact fun x I hi => star_mono (h x I hi) u

end Response.Cube
