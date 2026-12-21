module

public import CriticalQueryTrueResidualForestActualHoleRowAnchor
public import CriticalQueryTrueResidualForestActualHoleRMSTransfer
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem forest_degree_neighbor_abs_square (R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (D : ℕ) (g : X→ℝ) (hD : ∀ v∈R,(R.filter (G.Adj v)).card≤D) :
    (∑ v∈R,(∑ y∈R.filter (G.Adj v),|g y|)^2)≤(D:ℝ)^2*∑ y∈R,(g y)^2 := by
  have hC (v : X) (hv : v∈R) :
      (∑ y∈R.filter (G.Adj v),|g y|)^2≤(D:ℝ)*∑ y∈R.filter (G.Adj v),(g y)^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (R.filter (G.Adj v)) (fun _=>(1:ℝ)) (fun y=>|g y|)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hD v hv)
      (sum_nonneg (fun _ _=>sq_nonneg _)))
  have hSym :
      (∑ v∈R,∑ y∈R.filter (G.Adj v),(g y)^2)=
        ∑ y∈R,((R.filter (G.Adj y)).card:ℝ)*(g y)^2 := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    have hI (v : X) :
        (if G.Adj v y then (g y)^2 else 0)=(if G.Adj y v then (g y)^2 else 0) :=
      if_congr ⟨Adj.symm,Adj.symm⟩ rfl rfl
    simp_rw [hI]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  refine (sum_le_sum hC).trans ?_
  rw [←mul_sum,hSym]
  have h := sum_le_sum (s:=R) (fun y hy=>mul_le_mul_of_nonneg_right
      (by exact_mod_cast hD y hy : ((R.filter (G.Adj y)).card:ℝ)≤D) (sq_nonneg (g y)))
  rw [←mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring)

omit [DecidableEq X] in
/-- Demeaned hole RMS preserves the source degree variance and pays the
neighbor average at its L² scale; no substitution of sup variance. -/
theorem forest_hole_degree_rms_neighbor_transfer (H R : Finset X) (G : SimpleGraph X) [DecidableRel G.Adj]
    (hHR : H⊆R) (Dmax : ℕ) (hCap : ∀ x∈R,(R.filter (G.Adj x)).card≤Dmax)
    (old new : X→ℝ) (D M c e k U : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hm : ∑ x∈H,new x=(H.card:ℝ)*D)
    (hU : ∑ x∈R,(old x-M)^2≤U)
    (hRows : ∀ x∈H,|new x-c*old x|≤e+k*(∑ y∈R.filter (G.Adj x),|old y-M|)) :
    (∑ x∈H,1/(H.card:ℝ)*(new x/D-1)^2) ≤
      (2*c^2*U+4*(H.card:ℝ)*e^2+4*k^2*(Dmax:ℝ)^2*U)/((H.card:ℝ)*D^2) := by
  let E := fun x=>∑ y∈R.filter (G.Adj x),|old y-M|
  have h1 (x : X) (hx : x∈H) :
      (new x-c*M)^2≤2*c^2*(old x-M)^2+4*e^2+4*k^2*(E x)^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (hRows x hx) 2
    change |new x-c*old x|^2≤(e+k*(E x))^2 at he
    rw [sq_abs] at he
    nlinarith only [he,sq_nonneg (e-k*E x),sq_nonneg (new x-c*old x-c*(old x-M))]
  have h2 : (∑ x∈H,(E x)^2)≤(Dmax:ℝ)^2*U := by
    have h := (sum_le_sum_of_subset_of_nonneg hHR (fun x _ _=>sq_nonneg (E x))).trans
      (forest_degree_neighbor_abs_square R G Dmax (fun x=>old x-M) hCap)
    exact h.trans (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
  have h3 : (∑ x∈H,(old x-M)^2)≤U := (sum_le_sum_of_subset_of_nonneg hHR (fun _ _ _=>sq_nonneg _)).trans hU
  have h4 : (∑ x∈H,(new x-c*M)^2)≤2*c^2*U+4*(H.card:ℝ)*e^2+4*k^2*(Dmax:ℝ)^2*U := by
    refine (sum_le_sum h1).trans ?_
    simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    have hA := mul_le_mul_of_nonneg_left h3 (by positivity : 0≤2*c^2)
    have hB := mul_le_mul_of_nonneg_left h2 (by positivity : 0≤4*k^2)
    exact (add_le_add (add_le_add_right hA _) hB).trans_eq (by ring)
  have hs := degree_sum_centered_minimal H new D (c*M) hm
  have hEq : (∑ x∈H,1/(H.card:ℝ)*(new x/D-1)^2)=
      (∑ x∈H,(new x-D)^2)/((H.card:ℝ)*D^2) := by
    rw [sum_div]
    exact sum_congr rfl (fun _ _=>by field_simp [hD.ne',hN.ne'])
  rw [hEq]
  exact div_le_div_of_nonneg_right (hs.trans h4) (by positivity)

end
end JSP960.CriticalQuery.Predictable

