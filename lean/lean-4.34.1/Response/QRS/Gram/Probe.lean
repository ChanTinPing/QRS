module

public import Response.QRS.Gram.Scale
@[expose] public section

/-!
# A line-coefficient obstruction to bounded Gram amplification

This starts with the explicit diagonal coefficient tests in (8), not the
analytic step obtaining them by differences of actual experiments. The
proof works for any order d. The intended cases are d = 1 and d = 2.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

def denom (d j : ℕ) : ℝ := (d+j).descFactorial d

theorem denom_pos (d j : ℕ) : 0 < denom d j := by
  unfold denom
  exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_right d j)

def coeff (d m : ℕ) (a b : ℝ) :=
  ∑ j ∈ range (m+1), b^(d+j) * (a^(m-j) * (m.choose j : ℝ))^2 / denom d j

theorem centered (d m : ℕ) (w : ℝ) : coeff d m 0 w = w^(d+m) / denom d m := by
  unfold coeff
  rw [sum_eq_single_of_mem m (mem_range.mpr (Nat.lt_succ_self m))]
  · simp
  · intro j hj hn
    rw [mem_range] at hj
    simp [zero_pow (show m-j ≠ 0 by omega)]

theorem lower_bound (d m : ℕ) (a b : ℝ) (hb : 0 ≤ b) :
    b^d * ((√b + |a|)^2)^m ≤ ((m:ℝ)+1) * (coeff d m a b * denom d m) := by
  let g := fun j : ℕ => (√b)^j * |a|^(m-j) * (m.choose j : ℝ)
  have h := sum_mul_sq_le_sq_mul_sq (range (m+1)) (fun _ => (1 : ℝ)) g
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_add,
    Nat.cast_one] at h
  rw [←pow_mul,mul_comm 2 m,pow_mul,add_pow]
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hb d)).trans ?_
  rw [mul_left_comm,Finset.mul_sum,coeff,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)
  intro j hj
  have hd : denom d j ≤ denom d m := by
    rw [mem_range] at hj
    unfold denom
    exact_mod_cast Nat.descFactorial_le d (show d+j ≤ d+m by omega)
  have ge : b^d * g j ^ 2 = b^(d+j) * (a^(m-j) * (m.choose j : ℝ))^2 := by
    unfold g
    rw [mul_pow,mul_pow,←pow_mul,mul_comm j 2,pow_mul,sq_sqrt hb,←abs_pow,sq_abs,
      pow_add,mul_pow]
    ring
  rw [ge]
  rw [←div_le_iff₀ (denom_pos d m),div_le_div_iff₀ (denom_pos d m) (denom_pos d j)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

/-- An exponential cannot be bounded by another, slower exponential
times an affine factor. No uniformity across directions is used. -/
private theorem speed {A B b C : ℝ} (hb : 0 < b) (hA : 0 < A) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, b*A^m ≤ ((m:ℝ)+1)*(C*B^m)) : A ≤ B := by
  have h₁ := h 1
  norm_num at h₁
  have hB : 0 < B := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos hC he,mul_pos hb hA]
  by_contra! hn
  have hg : 1 < A/B := (one_lt_div hB).mpr hn
  have ht : Tendsto (fun m : ℕ => (((m:ℝ)+1)/(A/B)^m)*C) atTop (𝓝 0) := by
    simpa only [pow_one,pow_zero,←add_div,zero_add,zero_mul] using
      ((tendsto_pow_const_div_const_pow_of_one_lt 1 hg).add
        (tendsto_pow_const_div_const_pow_of_one_lt 0 hg)).mul_const C
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hb)).exists
  rw [div_pow,div_div_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ (pow_pos hA m)] at hm
  linarith only [hm,h m]

theorem slope {d : ℕ} {a b w K : ℝ} (hb : 0 < b)
    (h : ∀ m, coeff d m a b ≤ K * coeff d m 0 w) :
    (√b + |a|)^2 ≤ w := by
  have hh (m : ℕ) : b^d * ((√b + |a|)^2)^m ≤ ((m:ℝ)+1) * ((K*w^d)*w^m) := by
    refine (lower_bound d m a b hb.le).trans ?_
    have ht := mul_le_mul_of_nonneg_right (h m) (denom_pos d m).le
    rw [centered,mul_assoc,div_mul_cancel₀ _ (denom_pos d m).ne',pow_add,←mul_assoc] at ht
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have hc := hh 0
  simp only [Nat.cast_zero,zero_add,one_mul,pow_zero,mul_one] at hc
  exact speed (pow_pos hb d) (by positivity) ((pow_pos hb d).le.trans hc) hh

variable {I J : Type} [Fintype I] [Fintype J]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {x : I → ℝ} {d : ℕ}

def alpha (A : Matrix I I ℝ) (x y : I → ℝ) := mixed A y x / (2*q A x)
def beta (A : Matrix I I ℝ) (x y : I → ℝ) := alpha A x y ^ 2 - q A y / q A x

theorem shifted (hx : 0 < q A x) (v : I → ℝ) (t : ℝ) :
    q A (v+t • x) / q A x = (t+alpha A x v)^2 - beta A x v := by
  rw [line,beta,alpha]
  field_simp
  ring

/-- Constants are local to the chosen line, not uniform. -/
def Bounded (d : ℕ) (A P : Matrix I I ℝ) (x : I → ℝ) : Prop :=
  ∀ v, alpha A x v = 0 → ∃ K : ℝ, ∀ m,
    coeff d m (alpha P x v) (beta P x v) ≤ K * coeff d m 0 (beta A x v)

theorem Bounded.cone (hx : 0 < q A x) (px : 0 < q P x) (h : Bounded d A P x) :
    ∀ z, 0 ≤ q A z → 0 ≤ q P z := by
  intro z hz
  let t := alpha A x z
  let v := z + (-t) • x
  have hv : alpha A x v = 0 := by
    unfold alpha v t
    simp only [alpha,mixed,add_dotProduct,smul_dotProduct,mulVec_add,mulVec_smul,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold q at hx ⊢
    field_simp
    ring
  have he : v+t • x = z := by simp [v,add_assoc]
  have ha := shifted hx v t
  have hp := shifted px v t
  rw [he,hv,add_zero] at ha
  rw [he] at hp
  have hw : beta A x v ≤ t^2 := by linarith only [ha,div_nonneg hz hx.le]
  by_contra! hn
  have hc : (t+alpha P x v)^2 < beta P x v := by
    linarith only [hp,div_neg_of_neg_of_pos hn px]
  have hb : 0 < beta P x v := lt_of_le_of_lt (sq_nonneg _) hc
  obtain ⟨K,hK⟩ := h v hv
  have h₁ : √(beta P x v) + |alpha P x v| ≤ |t| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    exact (slope hb hK).trans hw
  have h₂ : |t+alpha P x v| < √(beta P x v) :=
    lt_sqrt_of_sq_lt (by rw [sq_abs]; exact hc)
  have h₃ := abs_add_le (t+alpha P x v) (-(alpha P x v))
  rw [add_neg_cancel_right, abs_neg] at h₃
  linarith only [h₁,h₂,h₃]

theorem Bounded.step {M : Matrix J I ℝ} (a : A.IsHermitian) (c : C.IsHermitian)
    (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x) (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (h : Bounded d A (Mᵀ*C*M) x) : ∃ r, Step A C M r :=
  (step_iff M a c ⟨_,hx⟩ pn).mpr (h.cone hx px)

theorem denom_choose (d m j : ℕ) :
    (m.choose j : ℝ) * denom d m = ((d+m).choose (d+j) : ℝ) * denom d j := by
  unfold denom
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  have h := (Nat.choose_mul (n:=d+m) (Nat.le_add_right d j))
  rw [Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at h
  norm_cast
  rw [mul_left_comm ((d+m).choose (d+j)),h]
  ring

theorem upper_bound (d m : ℕ) (a b : ℝ) (hb : 0 ≤ b) :
    coeff d m a b * denom d m ≤ ((√b + |a|)^2)^(d+m) := by
  let t := √b + |a|
  have ht : 0 ≤ t := add_nonneg (sqrt_nonneg _) (abs_nonneg _)
  have ht' : √b ≤ t := le_add_of_nonneg_right (abs_nonneg _)
  let g := fun (m j : ℕ) => (√b)^j * |a|^(m-j) * (m.choose j : ℝ)
  have hg (m : ℕ) : ∑ j ∈ range (m+1), g m j = t^m := (add_pow _ _ _).symm
  have hn (m j : ℕ) : 0 ≤ g m j := by unfold g; positivity
  have eqn (j : ℕ) :
      b^(d+j) * (a^(m-j) * (m.choose j : ℝ))^2 / denom d j * denom d m =
      (√b)^d * g m j * g (d+m) (d+j) := by
    rw [div_mul_eq_mul_div,div_eq_iff (denom_pos d j).ne']
    unfold g
    rw [Nat.add_sub_add_left]
    have h : b^(d+j) = (√b)^d * (√b)^j * (√b)^(d+j) := by
      rw [←pow_add,←sq,←pow_mul,mul_comm,pow_mul,sq_sqrt hb]
    rw [h,mul_pow,←sq_abs (a^(m-j)),abs_pow]
    linear_combination
      (√b)^d * (√b)^j * (√b)^(d+j) * (|a|^(m-j))^2 * (m.choose j : ℝ) *
        denom_choose d m j
  rw [coeff,Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ range (m+1), (√b)^d * g m j * t^(d+m) := by
          apply sum_le_sum
          intro j hj
          rw [eqn,←hg]
          rw [mem_range] at hj
          exact mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => hn _ i)
            (mem_range.mpr (by omega))) (mul_nonneg (by positivity) (hn _ _))
    _ = (√b)^d * t^m * t^(d+m) := by rw [←sum_mul,←mul_sum,hg]
    _ ≤ t^d * t^m * t^(d+m) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (sqrt_nonneg _) ht' _) (pow_nonneg ht _)) (pow_nonneg ht _)
    _ = _ := by rw [←pow_add,←sq,←pow_mul,mul_comm,pow_mul]

theorem cone_slope {a b w : ℝ} (hb : 0 < b) (h : ∀ t : ℝ, w ≤ t^2 → b ≤ (t+a)^2) :
    (√b + |a|)^2 ≤ w := by
  have ha : a^2 < w := by
    by_contra! hw
    have hh := h (-a) (by rwa [neg_sq])
    simp at hh
    exact hb.not_ge hh
  have hw : 0 ≤ w := (sq_nonneg _).trans ha.le
  have ht : |a| < √w := lt_sqrt_of_sq_lt (by rw [sq_abs]; exact ha)
  have he : b ≤ (√w - |a|)^2 := by
    rcases le_total 0 a with h₁|h₁
    · rw [abs_of_nonneg h₁,←neg_sq,neg_sub,sub_eq_neg_add]
      exact h (-√w) (by rw [neg_sq,sq_sqrt hw])
    · rw [abs_of_nonpos h₁,sub_neg_eq_add]
      exact h (√w) (sq_sqrt hw).ge
  have hs := (sqrt_le_iff.mpr ⟨sub_nonneg.mpr ht.le,he⟩)
  have hd : √b + |a| ≤ √w := le_sub_iff_add_le.mp hs
  exact (pow_le_pow_left₀ (by positivity) hd 2).trans (sq_sqrt hw).le

theorem from_cone (hd : 0 < d) (hx : 0 < q A x) (px : 0 < q P x)
    (h : ∀ z, 0 ≤ q A z → 0 ≤ q P z) (v : I → ℝ) (hv : alpha A x v = 0)
    (ha : 0 ≤ beta A x v) (hp : 0 ≤ beta P x v) (m : ℕ) :
    coeff d m (alpha P x v) (beta P x v) ≤ coeff d m 0 (beta A x v) := by
  rw [centered,le_div_iff₀ (denom_pos d m)]
  rcases hp.eq_or_lt with he|he
  · rw [←he]
    have hz (i : ℕ) : 0^(d+i) = (0 : ℝ) := zero_pow (by omega)
    simp only [coeff,hz,zero_mul,zero_div,sum_const_zero]
    exact pow_nonneg ha _
  · refine (upper_bound d m _ _ he.le).trans (pow_le_pow_left₀ (sq_nonneg _)
      (cone_slope he ?_) _)
    intro t ht
    have hs := shifted hx v t
    rw [hv,add_zero] at hs
    have hh : 0 ≤ q A (v + t • x) / q A x := hs.ge.trans' (sub_nonneg.mpr ht)
    have hq := h _ (by simpa using (le_div_iff₀ hx).mp hh)
    exact sub_nonneg.mp ((div_nonneg hq px.le).trans (shifted px v t).le)

/-- Arbitrary finite constants on individual lines already force
unit cost on every centered line. -/
theorem dichotomy (hd : 0 < d) (hx : 0 < q A x) (px : 0 < q P x)
    (ha : ∀ v, 0 ≤ beta A x v) (hp : ∀ v, 0 ≤ beta P x v) :
    Bounded d A P x ↔ ∀ v, alpha A x v = 0 → ∀ m,
      coeff d m (alpha P x v) (beta P x v) ≤ coeff d m 0 (beta A x v) := by
  constructor
  · exact fun hh v hv => from_cone hd hx px (hh.cone hx px) v hv (ha v) (hp v)
  · exact fun hh v hv => ⟨1,fun m => by simpa using hh v hv m⟩

theorem bounded_iff_step {M : Matrix J I ℝ} (a : A.IsHermitian) (c : C.IsHermitian)
    (hd : 0 < d) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0)
    (ha : ∀ v, 0 ≤ beta A x v) (hp : ∀ v, 0 ≤ beta (Mᵀ*C*M) x v) :
    Bounded d A (Mᵀ*C*M) x ↔ ∃ r, Step A C M r := by
  refine ⟨fun h => h.step a c hx px pn, fun h => ?_⟩
  rw [dichotomy hd hx px ha hp]
  exact fun v hv => from_cone hd hx px ((step_iff M a c ⟨_,hx⟩ pn).mp h) v hv (ha v) (hp v)

private theorem guarded {s : I → ℝ} (h : Guard A s) (u : I → ℝ) :
    q A u ≤ (s ⬝ᵥ u)^2 := by
  have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 u
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,vecMulVec_mulVec,
    dotProduct_smul,MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,dotProduct_comm u s] at hh
  rw [sq]
  exact hh

theorem guard_beta {s : I → ℝ} (h : Guard A s) (hx : 0 < q A x) (v : I → ℝ) :
    0 ≤ beta A x v := by
  have hs : s ⬝ᵥ x ≠ 0 := by
    intro he
    have hh := guarded h x
    rw [he] at hh
    linarith
  let t := -(s ⬝ᵥ v)/(s ⬝ᵥ x)
  have hh := guarded h (v+t • x)
  have hz : s ⬝ᵥ (v+t • x) = 0 := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul]
    unfold t
    rw [div_mul_cancel₀ _ hs,add_neg_cancel]
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hh
  have hn := div_nonpos_of_nonpos_of_nonneg hh hx.le
  rw [shifted hx] at hn
  exact (sq_nonneg _).trans (sub_nonpos.mp hn)

/-- Checking only the terminal geometry suffices for the converse.
As usual, a negative direction in the pullback excludes rank collapse. -/
theorem terminal {M : Matrix J I ℝ} {s : J → ℝ} (a : A.IsHermitian) (c : C.IsHermitian)
    (hd : 0 < d) (hx : 0 < q A x) (px : 0 < q (Mᵀ*C*M) x)
    (pn : ∃ z, q (Mᵀ*C*M) z < 0) (g : Guard C s) :
    Bounded d A (Mᵀ*C*M) x ↔ ∃ r, Step A C M r := by
  refine ⟨fun h => h.step a c hx px pn, ?_⟩
  rintro ⟨r,hr⟩
  have hg : Guard (Mᵀ*C*M) (Mᵀ *ᵥ s) := by
    unfold Guard at g ⊢
    have hg := g.conjTranspose_mul_mul_same M
    rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      mul_vecMulVec,vecMulVec_mul,←Matrix.mulVec_transpose] at hg
    exact hg
  exact (bounded_iff_step a c hd hx px pn (guard_beta (hr.guard_input g) hx)
    (guard_beta hg px)).mpr ⟨r,hr⟩

end Response.QRS.Gram.Probe

#print axioms Response.QRS.Gram.Probe.Bounded.step
#print axioms Response.QRS.Gram.Probe.dichotomy
#print axioms Response.QRS.Gram.Probe.bounded_iff_step
#print axioms Response.QRS.Gram.Probe.terminal
