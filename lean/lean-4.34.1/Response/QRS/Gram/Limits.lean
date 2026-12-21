module

public import Response.QRS.Gram.Stencil
@[expose] public section

/-!
# Finite differences of the line kernels

We need only a lower limit on the output side. Keep the first m+1
nonnegative squares, and take limits in a *finite* sum. The full input
limit is scalar, since the line was centered in the input geometry.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Real Finset Filter Topology

variable {ι : Type} [Fintype ι] {u c : ι → ℝ} {d m : ℕ} {f : ℝ → ℝ} {a b w K : ℝ}

def Series (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ z : ℝ, |z| < 1 → HasSum (fun j : ℕ => z^(d+j) / denom d j) (f z)

def lineKernel (d : ℕ) (f : ℝ → ℝ) (a b t s : ℝ) :=
  (1+a*t)^(d-1)*(1+a*s)^(d-1)*f (b*t*s/((1+a*t)*(1+a*s)))

def lineCost (d : ℕ) (f : ℝ → ℝ) (a b : ℝ) (u c : ι → ℝ) (z : ℝ) :=
  energy (lineKernel d f a b) c (fun i => u i*z)

theorem input (h : Stencil u c (d+m)) (hf : Series d f) (w : ℝ) :
    Tendsto (fun z => lineCost d f 0 w u c z / (z^(d+m))^2) (𝓝[≠] 0)
      (𝓝 (coeff d m 0 w)) := by
  let b := fun j : ℕ => if j < d then (0 : ℝ) else w^j / denom d (j-d)
  have hs : ∀ᶠ z in 𝓝 (0 : ℝ), HasSum (fun j => b j*z^j) (f (w*z)) := by
    have ht : Tendsto (fun z : ℝ => w*z) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (α:=ℝ) (x:=𝓝 0)).const_mul w
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (0:ℝ) zero_lt_one)] with z hz
    rw [dist_zero_right,Real.norm_eq_abs] at hz
    rw [←hasSum_nat_add_iff' d,sum_eq_zero (fun j hj => by
      simp only [b,ite_eq_left (mem_range.mp hj),zero_mul]),sub_zero]
    apply (hf _ hz).congr_fun
    intro j
    simp only [b,not_lt.mpr (Nat.le_add_right d j),ite_false,Nat.add_sub_cancel_left,
      Nat.add_comm j d,mul_pow]
    ring
  have ht : Tendsto (fun z : ℝ => z^2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id (α:=ℝ) (x:=𝓝 0)).pow 2).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    · have hne : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
      filter_upwards [hne] with z hz
      exact pow_ne_zero 2 hz
  have hi := (h.square.extract hs).comp ht
  rw [centered]
  have he : b (d+m) = w^(d+m) / denom d m := by simp [b]
  rw [he] at hi
  refine hi.congr' (Eventually.of_forall ?_)
  intro z
  simp only [Function.comp_apply,Fintype.sum_prod_type,lineCost,energy,cross,lineKernel,
    zero_mul,add_zero,one_pow,one_mul,div_one]
  rw [←pow_mul,←pow_mul,mul_comm 2]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by congr 2; ring

def feat (d j : ℕ) (a t : ℝ) := t^(d+j) / (1+a*t)^(j+1)

theorem feature_sum (hd : 0 < d) (hf : Series d f) {s t : ℝ}
    (ht : 0 < 1+a*t) (hs : 0 < 1+a*s) (h : |b*t*s/((1+a*t)*(1+a*s))| < 1) :
    HasSum (fun j => b^(d+j) / denom d j * (feat d j a t * feat d j a s))
      (lineKernel d f a b t s) := by
  apply ((hf _ h).mul_left ((1+a*t)^(d-1)*(1+a*s)^(d-1))).congr_fun
  intro j
  unfold feat
  rw [div_pow,mul_pow,mul_pow,mul_pow,
    show (1+a*t)^(d+j)=(1+a*t)^(d-1)*(1+a*t)^(j+1) by rw [←pow_add]; congr 1; omega,
    show (1+a*s)^(d+j)=(1+a*s)^(d-1)*(1+a*s)^(j+1) by rw [←pow_add]; congr 1; omega]
  have he := denom_pos d j
  field_simp

def costTerm (d : ℕ) (u c : ι → ℝ) (a b z : ℝ) (j : ℕ) :=
  b^(d+j) / denom d j * (∑ i, c i * feat d j a (u i*z))^2

theorem local_sum (hd : 0 < d) (hf : Series d f) (u c : ι → ℝ) (a b : ℝ) :
    ∀ᶠ z in 𝓝 (0:ℝ), HasSum (costTerm d u c a b z) (lineCost d f a b u c z) := by
  have h₁ : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i, 0 < 1+a*(u i*z) := by
    rw [eventually_all]
    intro i
    exact (show ContinuousAt (fun z => 1+a*(u i*z)) 0 by fun_prop).eventually
      (lt_mem_nhds (by norm_num))
  have h₂ : ∀ᶠ z in 𝓝 (0:ℝ), ∀ i j,
      |b*(u i*z)*(u j*z)/((1+a*(u i*z))*(1+a*(u j*z)))| < 1 := by
    simp only [eventually_all]
    intro i j
    exact (show ContinuousAt (fun z => |b*(u i*z)*(u j*z)/((1+a*(u i*z))*(1+a*(u j*z)))|) 0
      by fun_prop (disch:=norm_num)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h₁,h₂] with z h₁ h₂
  apply (hasSum_sum (s:=univ) (fun i _ => hasSum_sum (s:=univ)
    (fun j _ => (feature_sum hd hf (h₁ i) (h₁ j) (h₂ i j)).mul_left (c i*c j)))).congr_fun
  intro k
  simp only [costTerm,sq,Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem output (h : Stencil u c (d+m)) (a b : ℝ) :
    Tendsto (fun z => (∑ j ∈ range (m+1), costTerm d u c a b z j) / (z^(d+m))^2)
      (𝓝[≠] 0) (𝓝 (coeff d m a b)) := by
  unfold coeff
  simp_rw [Finset.sum_div]
  apply tendsto_finsetSum
  intro j hj
  have he := ((h.feature a (j:=j) (by rw [mem_range] at hj; omega)).pow 2).const_mul
    (b^(d+j) / denom d j)
  simp only [costTerm,feat,←mul_div_assoc]
  have ee : ((-a)^(m-j))^2=(a^(m-j))^2 :=
    by rw [←sq_abs,abs_pow,abs_neg,←abs_pow,sq_abs]
  simp only [div_pow,←mul_div_assoc] at he
  convert he using 2
  rw [mul_pow,mul_pow,ee]
  ring

/-- A comparison on a shrinking family of real finite tests implies
the same bound on the diagonal coefficient. -/
theorem extract (h : Stencil u c (d+m)) (hd : 0 < d) (hf : Series d f) (hb : 0 ≤ b)
    (test : ∀ᶠ z in 𝓝[≠] (0:ℝ), lineCost d f a b u c z ≤ K * lineCost d f 0 w u c z) :
    coeff d m a b ≤ K * coeff d m 0 w := by
  apply le_of_tendsto_of_tendsto (output h a b) ((input h hf w).const_mul K)
  filter_upwards [test,(local_sum hd hf u c a b).filter_mono nhdsWithin_le_nhds] with z hz hs
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine LE.le.trans ?_ hz
  rw [←hs.tsum_eq]
  apply hs.summable.sum_le_tsum
  intro j _
  exact mul_nonneg (div_nonneg (pow_nonneg hb _) (denom_pos d j).le) (sq_nonneg _)

theorem log_series : Series 1 (fun z => -log (1-z)) := by
  intro z hz
  apply (Real.hasSum_pow_div_log_of_abs_lt_one hz).congr_fun
  intro n
  simp only [denom,Nat.descFactorial_one,Nat.cast_add,Nat.cast_one,Nat.add_comm 1 n]

theorem likelihood_series : Series 2 (fun z => (1-z)*log (1-z)+z) := by
  intro z hz
  apply (selected_series hz.le).congr_fun
  intro n
  rw [denom,Nat.descFactorial_succ,Nat.descFactorial_one]
  rw [show 2+n-1=n+1 by omega]
  simp only [Nat.add_comm 2 n,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
    Nat.cast_mul,Observation.coeff]
  ring

end Response.QRS.Gram.Probe
#print axioms Response.QRS.Gram.Probe.extract
#print axioms Response.QRS.Gram.Probe.log_series
#print axioms Response.QRS.Gram.Probe.likelihood_series
