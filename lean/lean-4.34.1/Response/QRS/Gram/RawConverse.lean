module

public import Response.QRS.Gram.Limits
@[expose] public section

/-!
# A converse from actual log energies on positive records

The local hypothesis tests only finite centered lists near one positive
column. With one geometric guard on the output and a negative direction
of the pullback, even direction-dependent bounds imply a common bound 1.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {s : J → ℝ} {u c : ι → ℝ}

omit [Fintype I] in
theorem congr_pull (a : C.IsHermitian) (M : Matrix J I ℝ) :
    (Mᵀ*C*M).IsHermitian := by
  rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] at *
  rw [transpose_mul,transpose_mul,transpose_transpose,a,Matrix.mul_assoc]

-- Keep the original implicit section parameters of this public declaration.
set_option linter.unusedSectionVars false in
theorem pull_guard (g : Guard C s) (M : Matrix J I ℝ) :
    Guard (Mᵀ*C*M) (Mᵀ *ᵥ s) := by
  unfold Guard at g ⊢
  have hg := g.conjTranspose_mul_mul_same M
  rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
    mul_vecMulVec,vecMulVec_mul,←Matrix.mulVec_transpose] at hg
  exact hg

def point (x v : I → ℝ) (t : ℝ) := x+t • v

theorem point_eq (a : A.IsHermitian) (hx : 0 < q A x) (v : I → ℝ) (t r : ℝ) :
    form A (point x v t) (point x v r) =
      q A x*((1+alpha A x v*t)*(1+alpha A x v*r)-beta A x v*t*r) := by
  have e : v ⬝ᵥ A *ᵥ x = x ⬝ᵥ A *ᵥ v := by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial] at a
    rw [a,dotProduct_comm]
  simp only [point,form,beta,alpha,mixed,mulVec_add,mulVec_smul,add_dotProduct,
    smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,e]
  unfold q at hx ⊢
  field_simp
  ring

theorem point_near (u : ι → ℝ) (x v : I → ℝ) (hx : 0 < q A x) :
    ∀ᶠ z in 𝓝 (0 : ℝ), (∀ i, 0 < 1+alpha A x v*(u i*z)) ∧
      ∀ i j, 0 < form A (point x v (u i*z)) (point x v (u j*z)) := by
  refine Eventually.and ?_ ?_
  · rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun z => 1+alpha A x v*(u i*z)) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  · simp only [eventually_all]
    intro i j
    have hh : ContinuousAt (fun z => form A (point x v (u i*z)) (point x v (u j*z))) 0 := by
      simp only [form,point,mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    exact hh.eventually (lt_mem_nhds (by simpa [point,form,q] using hx))

theorem log_split (a : A.IsHermitian) (hx : 0 < q A x) (v : I → ℝ) (t r : ℝ)
    (ht : 0 < 1+alpha A x v*t) (hr : 0 < 1+alpha A x v*r)
    (hh : 0 < form A (point x v t) (point x v r)) :
    logCost (form A) (point x v t) (point x v r) =
      lineKernel 1 (fun z => -log (1-z)) (alpha A x v) (beta A x v) t r -
      log (q A x) - log (1+alpha A x v*t) - log (1+alpha A x v*r) := by
  rw [point_eq a hx] at hh
  have hu := pos_of_mul_pos_right hh hx.le
  rw [logCost,point_eq a hx,Real.log_mul hx.ne' hu.ne',lineKernel,one_sub_div (mul_pos ht hr).ne',
    Real.log_div hu.ne' (mul_pos ht hr).ne',Real.log_mul ht.ne' hr.ne']
  simp only [Nat.sub_self,pow_zero,one_mul]
  ring

theorem raw_line (a : A.IsHermitian) (hx : 0 < q A x) (v : I → ℝ)
    (u : ι → ℝ) (hc : ∑ i, c i = 0) :
    ∀ᶠ z in 𝓝 (0:ℝ), energy (logCost (form A)) c (fun i => point x v (u i*z)) =
      lineCost 1 (fun r => -log (1-r)) (alpha A x v) (beta A x v) u c z := by
  filter_upwards [point_near u x v hx] with z hz
  have e (i j : ι) := log_split a hx v _ _ (hz.1 i) (hz.1 j) (hz.2 i j)
  have vanish (f : ι → ℝ) : (∑ i, ∑ j, c i*c j*f i) = 0 := by
    simp only [←sum_mul,←mul_sum,hc,mul_zero,zero_mul,sum_const_zero]
  have vanish' (f : ι → ℝ) : (∑ i, ∑ j, c i*c j*f j) = 0 := by
    rw [sum_comm]
    simp only [←sum_mul,hc,zero_mul,sum_const_zero]
  simp only [lineCost,energy,cross,e,mul_sub,sum_sub_distrib,vanish,vanish',sub_zero]

/-- Each direction may choose its own constant. Within that direction,
test all centered finite lists but only arbitrarily near x. -/
def LocalRaw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (x : I → ℝ) : Prop :=
  ∀ v, alpha A x v = 0 → ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (u c : ι → ℝ),
    (∑ i, c i) = 0 → ∀ᶠ z in 𝓝[≠] (0:ℝ),
      energy (logCost (form C)) c (fun i => M *ᵥ point x v (u i*z)) ≤
      K * energy (logCost (form A)) c (fun i => point x v (u i*z))

theorem LocalRaw.bound (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (L : LocalRaw A C M x) :
    Bounded 1 A (Mᵀ*C*M) x := by
  intro v hv
  obtain ⟨K,hK⟩ := L v hv
  refine ⟨K, fun m => ?_⟩
  obtain ⟨c,hc⟩ := stencil (1+m)
  let u := fun i : Fin (1+m+1) => (i.val : ℝ)
  have hz : ∑ i, c i = 0 := by simpa [moment] using hc.kill 0 (by omega)
  apply extract hc zero_lt_one log_series (guard_beta (pull_guard g M) px v)
  filter_upwards [hK _ u c hz,(raw_line a hx v u hz).filter_mono nhdsWithin_le_nhds,
    (raw_line (congr_pull k M) px v u hz).filter_mono nhdsWithin_le_nhds] with z ht hi ho
  rw [hv] at hi
  rw [←hi,←ho]
  have hp (p r : I → ℝ) : logCost (form C) (M *ᵥ p) (M *ᵥ r) =
      logCost (form (Mᵀ*C*M)) p r := by
    rw [logCost,logCost,pull_form (B:=Mᵀ*C*M) (r:=1) (by rw [one_smul]),one_mul]
  simpa only [energy,cross,hp] using ht

/-- Global comparison on strictly positive input columns with positive
input diagonals and positive terminal orientation. No pairwise positivity
assumption is imposed. Both energies use the total real logarithm in
logCost, with log 0 = 0 and log t = log |t| for negative t. -/
def Raw (A : Matrix I I ℝ) (C : Matrix J J ℝ) (M : Matrix J I ℝ) (s : J → ℝ) (K : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (p : ι → I → ℝ) (c : ι → ℝ), (∑ i, c i) = 0 →
    (∀ i j, 0 < p i j) → (∀ i, 0 < form A (p i) (p i)) →
    (∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s) →
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ K * energy (logCost (form A)) c p

theorem positive_near (u : ι → ℝ) (v : I → ℝ) (hx : ∀ j, 0 < x j) :
    ∀ᶠ z in 𝓝 (0:ℝ), ∀ i j, 0 < point x v (u i*z) j := by
  simp only [eventually_all]
  intro i j
  have ht : ContinuousAt (fun z => point x v (u i*z) j) 0 := by
    simp only [point,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  exact ht.eventually (lt_mem_nhds (by simpa [point] using hx j))

theorem Raw.local_bound {K : ℝ} (h : Raw A C M s K) (hx : 0 < q A x)
    (hs : 0 < (M *ᵥ x) ⬝ᵥ s) (xp : ∀ j, 0 < x j) : LocalRaw A C M x := by
  intro v _
  refine ⟨K,?_⟩
  intro ι hι u c hc
  have hn : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < (M *ᵥ point x v (u i*z)) ⬝ᵥ s := by
    rw [eventually_all]
    intro i
    have ht : ContinuousAt (fun z => (M *ᵥ point x v (u i*z)) ⬝ᵥ s) 0 := by
      simp only [point,mulVec,dotProduct,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      fun_prop
    exact ht.eventually (lt_mem_nhds (by simpa [point] using hs))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [positive_near u v xp,point_near u x v hx,hn] with z h₁ h₂ h₃
  exact h _ _ _ hc h₁ (fun i => h₂.2 i i) h₃

theorem raw_iff_step (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (hs : 0 < (M *ᵥ x) ⬝ᵥ s) (xp : ∀ j, 0 < x j) :
    (∃ K, Raw A C M s K) ↔ ∃ r, Step A C M r := by
  constructor
  · rintro ⟨K,hK⟩
    exact ((hK.local_bound hx hs xp).bound a k g hx px).step a k hx px pn
  · rintro ⟨r,hr⟩
    refine ⟨1,?_⟩
    intro ι hι p c hc _ hp hps
    rw [one_mul]
    exact hr.raw g p hps hp hc

/-- No uniformity across lines is required; the conclusion also holds
on endpoint records with signed entries in the stated domains. -/
theorem LocalRaw.contracts (a : A.IsHermitian) (k : C.IsHermitian) (g : Guard C s)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (L : LocalRaw A C M x) (p : ι → I → ℝ) (hs : ∀ i, 0 < (M *ᵥ p i) ⬝ᵥ s)
    (hp : ∀ i, 0 < form A (p i) (p i)) (hc : ∑ i, c i = 0) :
    energy (logCost (form C)) c (fun i => M *ᵥ p i) ≤ energy (logCost (form A)) c p := by
  obtain ⟨r,hr⟩ := (L.bound a k g hx px).step a k hx px pn
  exact hr.raw g p hs hp hc

end Response.QRS.Gram.Probe

#print axioms Response.QRS.Gram.Probe.raw_iff_step
#print axioms Response.QRS.Gram.Probe.LocalRaw.contracts
