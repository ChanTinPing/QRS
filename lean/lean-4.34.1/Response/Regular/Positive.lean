module

public import Response.Regular.Schur
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
@[expose] public section

open Matrix Set
namespace Response.Regular
variable {I T : Type*} [Fintype I] [DecidableEq I]
    [TopologicalSpace T] [PreconnectedSpace T]

/-- Positivity cannot be lost along a nonsingular path of symmetric forms.
The proof uses the compact unit sphere, not a continuous choice of eigenbasis. -/
theorem positive_path (M : T → Matrix I I ℝ)
    (cont : ∀ i j, Continuous fun t => M t i j)
    (sym : ∀ t, (M t).IsHermitian)
    (inv : ∀ t, (M t).det ≠ 0) (t₀ : T) (initial : (M t₀).PosDef) (t : T) :
    (M t).PosDef := by
  let P := {u | (M u).PosDef}
  let Q := fun z : T × (I → ℝ) => star z.2 ⬝ᵥ (M z.1) *ᵥ z.2
  have hc : Continuous Q := by
    unfold Q dotProduct mulVec
    simp only [dotProduct]
    have h' (i j : I) : Continuous (fun z : T × (I → ℝ) => M z.1 i j) :=
      (cont i j).comp continuous_fst
    fun_prop
  have closed : IsClosed P := by
    have eq : P = ⋂ x : I → ℝ, {u | 0 ≤ Q (u,x)} := by
      ext u
      rw [mem_iInter]
      constructor
      · intro hu
        exact (posSemidef_iff_dotProduct_mulVec.mp (show (M u).PosDef from hu).posSemidef).2
      · intro hu
        have sem := PosSemidef.of_dotProduct_mulVec_nonneg (sym u) hu
        exact sem.posDef_iff_det_ne_zero.mpr (inv u)
    rw [eq]
    exact isClosed_iInter fun x => isClosed_le continuous_const
      (hc.comp (continuous_id.prodMk continuous_const))
  have op : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have hu' : (M u).PosDef := hu
    have subset : ({u} : Set T) ×ˢ Metric.sphere (0 : I → ℝ) 1 ⊆ {z | 0 < Q z} := by
      rintro ⟨v,x⟩ ⟨hv,hx⟩
      have eq : v = u := hv
      subst v
      apply hu'.dotProduct_mulVec_pos
      intro e
      change x = 0 at e
      simp [e] at hx
    obtain ⟨s,s',ho,_,h₁,h₂,h₃⟩ := generalized_tube_lemma
      isCompact_singleton (isCompact_sphere _ _) (isOpen_lt continuous_const hc) subset
    apply Filter.mem_of_superset (ho.mem_nhds (h₁ (mem_singleton _)))
    intro v hv
    apply PosDef.of_dotProduct_mulVec_pos (sym v)
    intro x hx
    have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : I → ℝ) 1 := by
      simp [norm_smul,ht.ne']
    have hq : 0 < Q (v,‖x‖⁻¹ • x) := h₃ ⟨hv,h₂ hx'⟩
    simp only [Q,star_trivial,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hq
    simp only [star_trivial]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right hq (by positivity)) (by positivity)
  have all := (show IsClopen P from ⟨closed,op⟩).eq_univ ⟨t₀,initial⟩
  exact show t ∈ P from all.symm ▸ mem_univ t


variable {J : Type*} [Fintype J] [DecidableEq J]
open scoped Matrix

/-- For deterministic reversal the Schur factor simplifies to 2I-S_c. -/
theorem reversal_det (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (D : Matrix J J ℝ) [Invertible A] :
    (1 - fromBlocks (-1) 0 0 (1 : Matrix J J ℝ) *
        (fromBlocks A B Bᴴ D - 1)).det =
      A.det * (1+1-D+Bᴴ*A⁻¹*B).det := by
  rw [det_one_sub_mul_comm, sub_mul, one_mul,
    show (1 : Matrix (I ⊕ J) (I ⊕ J) ℝ) = fromBlocks 1 0 0 1 from fromBlocks_one.symm]
  rw [fromBlocks_multiply]
  simp only [sub_eq_add_neg,neg_add_rev,fromBlocks_neg,fromBlocks_add,
    mul_neg,Matrix.mul_one,Matrix.mul_zero,zero_add,add_zero,neg_neg,neg_zero,add_neg_cancel_left]
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  simp [sub_eq_add_neg,add_assoc]

/-- Gaussian stability for the warning model. No square root or
pseudoinverse of the star covariance is needed. -/
theorem reversal_margin (A : T → Matrix I I ℝ) (B : T → Matrix I J ℝ)
    (D : T → Matrix J J ℝ) [∀ u, Invertible (A u)] (ca : Continuous A)
    (cb : Continuous B) (cd : Continuous D) (sa : ∀ u, (A u).IsHermitian)
    (sd : ∀ u, (D u).IsHermitian)
    (inv : ∀ u, (1 - fromBlocks (-1) 0 0 (1 : Matrix J J ℝ) *
        (fromBlocks (A u) (B u) (B u)ᴴ (D u) - 1)).det ≠ 0)
    (t₀ : T) (b₀ : B t₀ = 0) (d₀ : D t₀ = 1) (t : T) :
    (1+1-D t+(B t)ᴴ*(A t)⁻¹*B t).PosDef := by
  let M := fun u => 1+1-D u+(B u)ᴴ*(A u)⁻¹*B u
  have ci : Continuous fun u => (A u)⁻¹ := by
    apply continuous_iff_continuousAt.mpr
    intro u
    refine (continuousAt_matrix_inv (A u) ?_).comp (ca.continuousAt)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp
      (Matrix.isUnit_det_of_invertible (A u)))
  have cm : Continuous M := (continuous_const.sub cd).add
    ((cb.matrix_conjTranspose.matrix_mul ci).matrix_mul cb)
  apply positive_path M (fun i j => cm.matrix_elem i j) _ _ t₀ _ t
  · intro u
    unfold M IsHermitian
    rw [conjTranspose_add,conjTranspose_sub,conjTranspose_add,conjTranspose_one,
      (sd u).eq, conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (sa u).inv.eq,Matrix.mul_assoc]
  · intro u
    have h := inv u
    rw [reversal_det] at h
    exact right_ne_zero_of_mul h
  · simpa [M,b₀,d₀] using (PosDef.one : (1 : Matrix J J ℝ).PosDef)

end Response.Regular
