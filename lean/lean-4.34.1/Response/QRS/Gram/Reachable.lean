module

public import Response.QRS.Gram.CalibratedConverse
@[expose] public section

/-!
# Testing Gram geometry on reachable columns

This module works on the pullback P = Mᵀ C M. No condition is imposed
on the output alphabet outside the range of M.
-/
noncomputable section
namespace Response.QRS.Gram.Probe
open Matrix Real Finset Filter Topology Scale

variable {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
variable {A P : Matrix I I ℝ} {C : Matrix J J ℝ} {M : Matrix J I ℝ}
variable {x v : I → ℝ} {c : ι → ℝ} {p : ι → I → ℝ}

/-- A two-point test: one endpoint is fixed. -/
def Pair (P : Matrix I I ℝ) (x : I → ℝ) : Prop :=
  ∀ y, (∀ k, 0 < y k) → 0 < q P y → 0 < form P y x →
    0 ≤ 2*log (form P y x) - log (q P x) - log (q P y)

def normal (P : Matrix I I ℝ) (x : I → ℝ) := P *ᵥ ((√(q P x))⁻¹ • x)

theorem normal_iff (a : P.IsHermitian) (hx : 0 < q P x) :
    Guard P (normal P x) ↔ ∀ v, form P v x = 0 → q P v ≤ 0 := by
  have hsym : P.IsSymm := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial] at a
    exact a
  have hs : 0 < √(q P x) := sqrt_pos.mpr hx
  let e := (√(q P x))⁻¹ • x
  have he : form P e e = 1 := by
    unfold e
    rw [form,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      smul_eq_mul,←mul_assoc,←mul_inv,←sq,sq_sqrt hx.le]
    exact inv_mul_cancel₀ hx.ne'
  unfold Guard normal
  rw [anchor_iff hsym he]
  unfold q at hs
  simp only [e,form,mulVec_smul,dotProduct_smul,smul_eq_mul,mul_eq_zero,
    (inv_pos.mpr hs).ne',false_or,q]

theorem normal_of_pair (a : P.IsHermitian) (hx : 0 < q P x)
    (xp : ∀ k, 0 < x k) (h : Pair P x) : Guard P (normal P x) := by
  rw [normal_iff a hx]
  intro v hv
  have he : x ⬝ᵥ P *ᵥ v = 0 := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial] at a
    rw [Matrix.dotProduct_mulVec,←mulVec_transpose,a,dotProduct_comm]
    exact hv
  have hne : ∀ᶠ z : ℝ in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
  obtain ⟨z,hz,hp⟩ := (hne.and ((positive_near (fun _ : Unit => (1:ℝ)) v xp).filter_mono
    nhdsWithin_le_nhds)).exists
  by_contra! hn
  have hi : q P x < q P (x+z • v) := by
    rw [Scale.line,mixed,he,show v ⬝ᵥ P *ᵥ x = 0 from hv]
    linarith [mul_pos hn (sq_pos_of_ne_zero hz)]
  have hh : form P (x+z • v) x = q P x := by
    rw [form,add_dotProduct,smul_dotProduct,smul_eq_mul,show v ⬝ᵥ P *ᵥ x = 0 from hv,
      mul_zero,add_zero]
    rfl
  have hl := h _ (by simpa [point] using hp ()) (hx.trans hi) (hh.symm ▸ hx)
  rw [hh] at hl
  linarith [Real.log_lt_log hx hi]

theorem pair_of_normal (hx : 0 < q P x) (g : Guard P (normal P x)) : Pair P x := by
  intro y _ hy h
  have hd := g.dotProduct_mulVec_nonneg y
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,vecMulVec_mulVec,
    dotProduct_smul,MulOpposite.smul_eq_mul_unop,MulOpposite.unop_op,dotProduct_comm _ y,
    normal,mulVec_smul,dotProduct_smul,smul_eq_mul] at hd
  change q P y ≤ ((√(q P x))⁻¹ * form P y x) * ((√(q P x))⁻¹ * form P y x) at hd
  rw [←sq,mul_pow,inv_pow,sq_sqrt hx.le,←div_eq_inv_mul,le_div_iff₀ hx] at hd
  have ht := Real.log_le_log (mul_pos hy hx) hd
  rw [log_mul hy.ne' hx.ne',log_pow] at ht
  norm_num at ht
  linarith

/-- Both experiments use one common list of four strictly positive
probability columns. Each probability vector may put weight zero on
some of the four. -/
def Four (P : Matrix I I ℝ) (x : I → ℝ) : Prop :=
  ∀ (p : Fin 4 → I → ℝ) (a b : Fin 4 → ℝ),
    experiment x p a → experiment x p b → 0 ≤ price P x p (a-b)

private def nodes : Fin 4 → ℝ := ![-3,-1,1,3]
private def left : Fin 4 → ℝ := ![0,3/4,0,1/4]
private def right : Fin 4 → ℝ := ![1/4,0,3/4,0]
private def signs : Fin 4 → ℝ := fun i => (left i-right i)/12

private theorem cubic : Stencil nodes signs (2+1) := by
  constructor
  · intro k hk
    interval_cases k <;> norm_num [moment,Fin.sum_univ_succ,signs,nodes,left,right]
  · norm_num [moment,Fin.sum_univ_succ,signs,nodes,left,right]

private theorem make_exp (x v : I → ℝ) (z : ℝ) (hx : law x)
    (hp : ∀ i j, 0 < point x v (nodes i*z) j) (a : Fin 4 → ℝ)
    (ha : ∀ i, 0 ≤ a i) (h₀ : ∑ i, a i = 1) (h₁ : ∑ i, a i*nodes i = 0) :
    let p := fun i => point x v (nodes i*z)
    let r := fun i => ∑ j, p i j
    experiment x (normCol r p) (wtCol r a) := by
  let p := fun i => point x v (nodes i*z)
  let r := fun i => ∑ j, p i j
  have hne : (univ : Finset I).Nonempty := by
    by_contra he
    have hz := not_nonempty_iff_eq_empty.mp he
    have hh := hx.2
    rw [hz,sum_empty] at hh
    norm_num at hh
  have hr : ∀ i, 0 < r i := fun i => sum_pos (fun j _ => hp i j) hne
  have hh (k : I) : ∑ i, a i * p i k = x k := by
    simp only [p,point,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,
      ←mul_assoc,←sum_mul,h₀,h₁,zero_mul,one_mul,add_zero]
  refine ⟨?_,fun i => mul_nonneg (ha i) (hr i).le,?_,?_⟩
  · intro i
    refine ⟨fun j => mul_pos (inv_pos.mpr (hr i)) (hp i j),?_⟩
    simp only [normCol,Pi.smul_apply,smul_eq_mul,←mul_sum]
    exact inv_mul_cancel₀ (hr i).ne'
  · change (∑ i, a i*(∑ j, p i j)) = 1
    simp_rw [mul_sum]
    rw [sum_comm]
    simp only [hh,hx.2]
  · intro k
    rw [←hh k]
    apply sum_congr rfl
    intro i _
    change a i * r i * ((r i)⁻¹ * p i k) = a i * p i k
    rw [mul_assoc,mul_inv_cancel_left₀ (hr i).ne']

private theorem Four.stencil_test (h : Four P x) (xp : law x) (v : I → ℝ) (z : ℝ)
    (hp : ∀ i j, 0 < point x v (nodes i*z) j) :
    0 ≤ price P x (fun i => point x v (nodes i*z)) signs := by
  let p := fun i => point x v (nodes i*z)
  let r := fun i => ∑ j, p i j
  have hi := make_exp x v z xp hp left
    (by intro i; fin_cases i <;> norm_num [left]) (by norm_num [left,Fin.sum_univ_succ])
    (by norm_num [left,nodes,Fin.sum_univ_succ])
  have hj := make_exp x v z xp hp right
    (by intro i; fin_cases i <;> norm_num [right]) (by norm_num [right,Fin.sum_univ_succ])
    (by norm_num [right,nodes,Fin.sum_univ_succ])
  have hr : ∀ i, 0 < r i := by
    intro i
    apply sum_pos (fun j _ => hp i j)
    by_contra he
    have hz := not_nonempty_iff_eq_empty.mp he
    have hh := xp.2
    rw [hz,sum_empty] at hh
    norm_num at hh
  have hh : 0 ≤ price P x (normCol r p) (wtCol r left - wtCol r right) := h _ _ _ hi hj
  have hn : wtCol r left - wtCol r right = wtCol r (left-right) := by
    funext i
    exact (sub_mul _ _ _).symm
  rw [hn,normalized_price (p:=p) (c:=left-right) _ P x r hr] at hh
  · have he : price P x p signs = price P x p (left-right) / 144 := by
      simp only [price,signs,Pi.sub_apply,Finset.sum_div]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    exact he.symm ▸ div_nonneg hh (by norm_num : (0:ℝ) ≤ 144)
  · exact line_cal x v z (by norm_num [left,right,Fin.sum_univ_succ])
      (by norm_num [nodes,left,right,Fin.sum_univ_succ])

theorem Four.guard (h : Four P x) (a : P.IsHermitian) (hx : 0 < q P x) (xp : law x) :
    Guard P (normal P x) := by
  rw [normal_iff a hx]
  intro v hv
  have he : x ⬝ᵥ P *ᵥ v = 0 := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial] at a
    rw [Matrix.dotProduct_mulVec,←mulVec_transpose,a,dotProduct_comm]
    exact hv
  have ha : alpha P x v = 0 := by
    simp only [alpha,mixed,show v ⬝ᵥ P *ᵥ x = 0 from hv,he,zero_add,zero_div]
  have hc : ∑ i, signs i = 0 := by simpa [moment] using cubic.kill 0 (by decide)
  have hu : ∑ i, signs i*nodes i = 0 := by simpa [moment] using cubic.kill 1 (by decide)
  have ht := input cubic likelihood_series (beta P x v)
  have hpos : 0 ≤ coeff 2 1 0 (beta P x v) := by
    apply ge_of_tendsto ht
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [positive_near nodes v xp.1,like_line a hx v hc hu] with z hp eqn
    rw [ha] at eqn
    rw [←eqn]
    exact div_nonneg (h.stencil_test xp v z hp) (sq_nonneg _)
  rw [centered] at hpos
  by_contra! hn
  have hb : beta P x v < 0 := by rw [beta,ha]; linarith [div_pos hn hx]
  have hh : beta P x v ^ (2+1) < 0 := by
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb.ne) hb
  exact hpos.not_gt (div_neg_of_neg_of_pos hh (denom_pos 2 1))

theorem four_of_guard (hx : 0 < q P x) (ha : ∀ y, law y → 0 ≤ q P y)
    {s : I → ℝ} (g : Guard P s) : Four P x := by
  intro p a b h₁ h₂
  have hc := h₁.balance h₂
  have hg : (P-P).PosSemidef := by rw [sub_self]; exact PosSemidef.zero
  have hp := selected_psd g hg (fun _ : Fin 4 => ()) p (fun _ => x) (a-b) (fun _ => 1)
    (fun j F => by rw [←sum_mul,hc j,zero_mul]) (fun i => ha _ (h₁.1 i)) (fun _ => hx)
    (by intro i hi; norm_num at hi)
  simpa only [price,energy,cross,selectedCost,id_eq,mul_one,div_one,q,form] using hp.1

theorem pair_iff_four (a : P.IsHermitian) (hx : 0 < q P x) (xp : law x)
    (ha : ∀ y, law y → 0 ≤ q P y) : Pair P x ↔ Four P x :=
  ⟨fun h => four_of_guard hx ha (normal_of_pair a hx xp.1 h),
    fun h => pair_of_normal hx (h.guard a hx xp)⟩

end Response.QRS.Gram.Probe
#print axioms Response.QRS.Gram.Probe.normal_of_pair
#print axioms Response.QRS.Gram.Probe.Four.guard
#print axioms Response.QRS.Gram.Probe.pair_iff_four
