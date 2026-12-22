module

-- Unverified source: retain the sign of the physical centered Gram.
public import TrueFourCycleIndependentTwoSidedEdgeMatrix
public import TrueFourCyclePrefixSignedGradientAssembly
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival Finset Matrix
open scoped Classical BigOperators
noncomputable section

def twoSidePhysicalMask (n : ℕ) (g : Graph) (u v : Fin n) : Bool :=
  decide (u≠v ∧ canonicalEdge u.val v.val∈g.toFinset)

theorem two_side_matrix_respects_mask (n : ℕ) (g : Graph) (f : CutEdge g→ℝ)
    (u v : Fin n) (h : twoSidePhysicalMask n g u v=false) : twoSidePhysicalMatrix n g f u v=0 := by
  have h' : ¬(u≠v ∧ canonicalEdge u.val v.val∈g.toFinset) := by
    intro hh
    unfold twoSidePhysicalMask at h
    rw [decide_eq_true hh] at h
    contradiction
  exact dite_eq_right h'

theorem two_side_mask_codegree (n : ℕ) (g : Graph) (u v : Fin n) :
    (((univ : Finset (Fin n)).filter (fun z=>twoSidePhysicalMask n g u z=true ∧
        twoSidePhysicalMask n g v z=true)).card:ℝ) =
      signedSquare (prefixAdjacency g) u v := by
  rw [←sum_boole]
  unfold signedSquare
  apply Finset.sum_congr rfl
  intro z _
  rw [prefixAdjacency_symm g z v]
  unfold prefixAdjacency twoSidePhysicalMask
  simp only [List.mem_toFinset,decide_eq_true_eq]
  by_cases h : u≠z ∧ canonicalEdge u.val z.val∈g <;>
    by_cases h' : v≠z ∧ canonicalEdge v.val z.val∈g <;> simp [h,h']

theorem two_side_host_centered_pointwise (n : ℕ) (g : Graph) (f : CutEdge g→ℝ)
    {p c δ : ℝ} (hp : 0≤p) (hδ : 0≤δ)
    (hf : ∀ e,|f e-1|≤δ) (hc : |c-p|≤δ*p) (u v : Fin n) :
    |signedCenter (twoSidePhysicalMatrix n g f) c u v -
      signedCenter (prefixAdjacency g) p u v|≤δ*(prefixAdjacency g u v+p) := by
  by_cases h : u=v
  · subst v
    simpa [signedCenter,twoSidePhysicalMatrix,prefixAdjacency] using mul_nonneg hδ hp
  · by_cases he : canonicalEdge u.val v.val∈g
    · have hUV : u≠v ∧ canonicalEdge u.val v.val∈g.toFinset := ⟨h,List.mem_toFinset.mpr he⟩
      let e : CutEdge g := ⟨canonicalEdge u.val v.val,hUV.2⟩
      simp only [signedCenter,prefixAdjacency,ite_eq_right h,he,and_true,ite_eq_left h,sub_zero,
        twoSidePhysicalMatrix,dite_eq_left hUV]
      change |f e-c-(1-p)| ≤ δ*(1+p)
      rw [show f e-c-(1-p)=(f e-1)-(c-p) by ring,mul_add,mul_one]
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (add_le_add (hf e) (by simpa only [abs_neg] using hc))
    · have hUV : ¬(u≠v ∧ canonicalEdge u.val v.val∈g.toFinset) :=
        fun hh=>he (List.mem_toFinset.mp hh.2)
      simp only [signedCenter,prefixAdjacency,h,ite_false,he,and_false,
        twoSidePhysicalMatrix,dite_eq_right hUV,sub_zero,zero_add]
      rw [show (0:ℝ)-c-(0-p)=-(c-p) by ring,abs_neg]
      exact hc

theorem two_side_signed_host_offdiag (n : ℕ) (g : Graph) (f : CutEdge g→ℝ)
    {p c δ ε D : ℝ} (hp : 0≤p) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hD : D=(n:ℝ)*p^2)
    (hf : ∀ e,|f e-1|≤δ) (hc : |c-p|≤δ*p)
    (hRow : ∀ u : Fin n,(∑ w,prefixAdjacency g u w)≤2*(n:ℝ)*p)
    (hCode : ∀ u v : Fin n,u≠v→signedSquare (prefixAdjacency g) u v≤2*D)
    (hCenter : ∀ u v : Fin n,u≠v→
        |signedSquare (signedCenter (prefixAdjacency g) p) u v|≤3*ε*D+2*p)
    (u v : Fin n) (huv : u≠v) :
    |signedSquare (signedCenter (twoSidePhysicalMatrix n g f) c) u v|≤(3*ε+28*δ)*D+2*p := by
  let W := signedCenter (twoSidePhysicalMatrix n g f) c
  have hCol : (∑ w,prefixAdjacency g w v)≤2*(n:ℝ)*p := by
    simp_rw [prefixAdjacency_symm g _ v]
    exact hRow v
  have hPert := prefixAdjacency_perturbed_square g W hp hδ hδ₁
    (two_side_host_centered_pointwise n g f hp hδ hf hc) (hCode u v huv) (hRow u) hCol
  have hBudget : 4*δ*(2*D+2*p*(2*(n:ℝ)*p)+(n:ℝ)*p^2)=28*δ*D := by rw [hD]; ring
  rw [hBudget] at hPert
  have hTri := abs_sub_le (signedSquare W u v)
    (signedSquare (signedCenter (prefixAdjacency g) p) u v) 0
  simp only [sub_zero] at hTri
  refine hTri.trans ?_
  exact (add_le_add hPert (hCenter u v huv)).trans_eq (by ring)

#print axioms two_side_mask_codegree
#print axioms two_side_signed_host_offdiag
end
end JSP960.TrueFourCycle
