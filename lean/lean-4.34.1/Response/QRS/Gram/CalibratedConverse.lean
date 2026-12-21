module

public import Response.QRS.Gram.Experiments
@[expose] public section

/-!
# Recovering matrix order from actual calibrated comparisons

Input experiments use strictly positive probability columns and may
place zero weight on individual records. The output is conditionally
reweighted, including the transformed prior. A single interior prior
suffices. After the converse one may apply Step.selected at other
priors too, with nonnegative (not necessarily positive) posteriors.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {s : J → ℝ} {u c : ι → ℝ} {p : ι → I → ℝ}

omit [Fintype I] in
theorem line_cal (x v : I → ℝ) (z : ℝ) (hz : ∑ i, c i = 0) (hu : ∑ i, c i * u i = 0) :
    calibrated (fun i => point x v (u i*z)) c := by
  intro k
  simp only [point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
    ←mul_assoc,←sum_mul,hz,hu,zero_mul,zero_add]

theorem like_split (a : A.IsHermitian) (hx : 0 < q A x) (v : I → ℝ) (t r : ℝ)
    (ht : 0 < 1+alpha A x v*t) (hr : 0 < 1+alpha A x v*r)
    (hh : 0 < form A (point x v t) (point x v r)) :
    let w := form A (point x v t) (point x v r) / q A x
    entropy w =
      lineKernel 2 (fun z => (1-z)*log (1-z)+z) (alpha A x v) (beta A x v) t r +
      w*log (1+alpha A x v*t) + w*log (1+alpha A x v*r) - beta A x v*t*r := by
  rw [point_eq a hx] at hh
  have hu := pos_of_mul_pos_right hh hx.le
  dsimp only
  rw [point_eq a hx,mul_div_cancel_left₀ _ hx.ne',entropy,lineKernel,
    one_sub_div (mul_pos ht hr).ne',Real.log_div hu.ne' (mul_pos ht hr).ne',
    Real.log_mul ht.ne' hr.ne']
  simp only [show 2-1=(1:ℕ) from rfl,pow_one]
  field_simp
  ring

theorem like_line (a : A.IsHermitian) (hx : 0 < q A x) (v : I → ℝ)
    (hc : ∑ i, c i = 0) (hu : ∑ i, c i*u i = 0) :
    ∀ᶠ z in 𝓝 (0:ℝ), price A x (fun i => point x v (u i*z)) c =
      lineCost 2 (fun r => (1-r)*log (1-r)+r) (alpha A x v) (beta A x v) u c z := by
  filter_upwards [point_near u x v hx] with z hz
  have e (i j : ι) := like_split a hx v _ _ (hz.1 i) (hz.1 j) (hz.2 i j)
  have cal := line_cal x v z hc hu
  have ep : (∑ i, ∑ j, c i*c j*(beta A x v*(u i*z)*(u j*z))) = 0 := by
    calc
      _ = ∑ i, c i*beta A x v*u i*z^2*∑ j, c j*u j := by
        simp only [Finset.mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp only [hu,mul_zero,sum_const_zero]
  simp only [price,lineCost,energy,cross,e,mul_add,mul_sub,sum_add_distrib,
    sum_sub_distrib,ep,sub_zero]
  have ht (i j : ι) (r : ℝ) : c i*c j*(form A (point x v (u i*z))
      (point x v (u j*z))/q A x * r) = c i*c j * (form A (point x v (u i*z))
      (point x v (u j*z))/q A x) * r := (mul_assoc _ _ _).symm
  simp only [ht,row_cancel cal,column_cancel cal,add_zero]

theorem Trials.bound {K : ℝ} (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (xp : law x)
    (hr : 0 < retained M x) (h : Trials A C M x K) : Bounded 2 A (Mᵀ*C*M) x := by
  intro v hv
  refine ⟨K, fun m => ?_⟩
  obtain ⟨c,hc⟩ := stencil (2+m)
  let u := fun i : Fin (2+m+1) => (i.val : ℝ)
  have hz : ∑ i, c i = 0 := by simpa [moment] using hc.kill 0 (by omega)
  have hu : ∑ i, c i*u i = 0 := by simpa [moment,u] using hc.kill 1 (by omega)
  have hn : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < retained M (point x v (u i*z)) := by
    rw [eventually_all]
    intro i
    have ht : ContinuousAt (fun z => retained M (point x v (u i*z))) 0 := by
      simp only [point,retained,mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    exact ht.eventually (lt_mem_nhds (by simpa [point] using hr))
  apply extract hc (by decide) likelihood_series (guard_beta (pull_guard g M) px v)
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [positive_near u v xp.1,hn,like_line a hx v hz hu,
    like_line (congr_pull k M) px v hz hu] with z hp hr' hi ho
  rw [hv] at hi
  rw [←hi,←ho]
  exact h.pulled xp hp (line_cal x v z hz hu) hr hr'

theorem experiment.balance {a b : ι → ℝ} (h : experiment x p a) (k : experiment x p b) :
    calibrated p (a-b) := by
  intro j
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,h.2.2.2,k.2.2.2,sub_self]

theorem from_step {r : ℝ} (h : Step A C M r) (g : Guard C s)
    (mm : ∀ j k, 0 ≤ M j k) (hx : 0 < q A x) (xp : law x)
    (ha : ∀ y, law y → 0 ≤ q A y) : Trials A C M x 1 := by
  intro ι hι p w₀ w₁ h₀ h₁
  rw [one_mul]
  have hc := h₁.balance h₀
  have hd := h.selected g mm (fun _ : ι => ()) p (fun _ => x) (w₁-w₀)
    (fun i k => ((h₀.1 i).1 k).le) (fun _ j => (xp.1 j).le)
    (fun j F => by rw [←sum_mul,hc j,zero_mul]) (fun i => ha _ (h₀.1 i)) (fun _ => hx)
  exact hd.2

theorem prior_alive (mm : ∀ j k, 0 ≤ M j k) (xp : law x) (px : 0 < q (Mᵀ*C*M) x) :
    0 < retained M x := by
  have hh : 0 ≤ retained M x :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (mm j k) (xp.1 k).le
  rcases hh.eq_or_lt with he|he
  · have hz := killed mm (fun k => (xp.1 k).le) he.symm
    have h := pull_form (M:=M) (C:=C) (r:=1) (B:=Mᵀ*C*M) (one_smul _ _).symm x x
    rw [hz,form,zero_dotProduct,one_mul] at h
    exact ((show 0 < form (Mᵀ*C*M) x x from px).ne h).elim
  · exact he

theorem trials_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (mm : ∀ j i, 0 ≤ M j i) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y) :
    (∃ K, Trials A C M x K) ↔ ∃ r, Step A C M r := by
  constructor
  · rintro ⟨K,h⟩
    exact (h.bound a k g hx px xp (prior_alive mm xp px)).step a k hx px pn
  · rintro ⟨r,h⟩
    exact ⟨1,from_step h g mm hx xp ha⟩

/-- A bounded comparison of actual posterior experiments at one prior
implies a global record comparison, with a non-tilted coefficient list. -/
theorem Trials.raw {K : ℝ} (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (mm : ∀ j i, 0 ≤ M j i) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (xp : law x) (h : Trials A C M x K)
    (p : ι → I → ℝ) (hs : ∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s)
    (hp : ∀ i, 0 < form A (p i) (p i)) (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  obtain ⟨r,hr⟩ := (h.bound a k g hx px xp (prior_alive mm xp px)).step a k hx px pn
  exact hr.raw g p hs hp hc

theorem raw_iff_trials (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (mm : ∀ j i, 0 ≤ M j i) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (xp : law x) (ha : ∀ y, law y → 0 ≤ q A y)
    (hs : 0 < (M *ᵥ x) ⬝ᵥ s) :
    (∃ K, Raw A C M s K) ↔ ∃ K, Trials A C M x K :=
  (raw_iff_step a k g hx px pn hs xp.1).trans (trials_iff_step a k g mm hx px pn xp ha).symm

end Response.QRS.Gram.Probe

#print axioms Response.QRS.Gram.Probe.trials_iff_step
#print axioms Response.QRS.Gram.Probe.Trials.raw
#print axioms Response.QRS.Gram.Probe.raw_iff_trials
