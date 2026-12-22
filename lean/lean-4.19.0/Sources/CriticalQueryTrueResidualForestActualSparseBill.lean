module

public import CriticalQueryTrueResidualForestActualEditOmission
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V E Ω α : Type*} [Fintype V] [Fintype E] [Fintype Ω] [Fintype α]

theorem forest_candidates_card_le_square (a b : E→V)
    (hI : Function.Injective (fun i=>s(a i,b i))) :
    Fintype.card E≤(Fintype.card V)^2 := by
  have hh : Function.Injective (fun e=>(a e,b e)) := fun _ _ h=>hI (congrArg (Function.uncurry Sym2.mk) h)
  have h := Fintype.card_le_of_injective _ hh
  rw [Fintype.card_prod,←pow_two] at h
  exact h

/-- Convenient bound in the sparse remainder window. All averages are
with the actual source law (possibly still conditional on the fixed bag). -/
theorem forest_physical_sparse_remainder_bill
    (a b : E→V) (hI : Function.Injective (fun i=>s(a i,b i))) (p L : ℝ)
    (hp : 0≤p) (hp4 : p≤1/4) (hSparse : p*(Fintype.card V:ℝ)≤2)
    (P : FiniteLaw Ω) (δ cubic bad : Ω→ℝ) (hCubic : ∀ w,0≤cubic w) (hBad : ∀ w,0≤bad w) :
    √((4/(1-p))*(2*(p*(Fintype.card E:ℝ)+(1-p)*(Fintype.card V:ℝ))*
          mean P (fun w=>(4*δ w)^2)+
       4*L^2*(p*(Fintype.card V:ℝ)+1-p)*mean P cubic + mean P bad))≤
    √(576*(Fintype.card V:ℝ)*mean P (fun w=>(δ w)^2)+72*L^2*mean P cubic+6*mean P bad) := by
  let N := (Fintype.card V:ℝ)
  have hN : 0≤N := Nat.cast_nonneg _
  have hE : (Fintype.card E:ℝ)≤N^2 := by unfold N; exact_mod_cast forest_candidates_card_le_square a b hI
  have hU : p*(Fintype.card E:ℝ)+(1-p)*N≤3*N := by
    have h₁ := mul_le_mul_of_nonneg_left hE hp
    have h₂ := mul_le_mul_of_nonneg_right hSparse hN
    nlinarith only [h₁,h₂,mul_nonneg hp hN]
  have hJ : p*N+1-p≤3 := by linarith
  have hK : 4/(1-p)≤6 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hC : 0≤mean P cubic := sum_nonneg (fun w _=>mul_nonneg (P.nonneg w) (hCubic w))
  have hB : 0≤mean P bad := sum_nonneg (fun w _=>mul_nonneg (P.nonneg w) (hBad w))
  have hD : 0≤mean P (fun w=>(δ w)^2) := sum_nonneg (fun w _=>mul_nonneg (P.nonneg w) (sq_nonneg _))
  have hEq : mean P (fun w=>(4*δ w)^2)=16*mean P (fun w=>(δ w)^2) := by
    unfold mean
    rw [mul_sum]
    exact sum_congr rfl (fun w _=>by ring)
  rw [hEq]
  apply Real.sqrt_le_sqrt
  change (4/(1-p))*(2*(p*(Fintype.card E:ℝ)+(1-p)*N)*(16*mean P (fun w=>(δ w)^2))+
       4*L^2*(p*N+1-p)*mean P cubic+mean P bad)≤_
  have hD' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hU (by norm_num : (0:ℝ)≤2)) (mul_nonneg (by norm_num : (0:ℝ)≤16) hD)
  have hC' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJ (by positivity : 0≤4*L^2)) hC
  have hS : 0≤2*(3*N)*(16*mean P (fun w=>(δ w)^2))+4*L^2*3*mean P cubic+mean P bad := by positivity
  exact ((mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add hD' hC') _)
    (div_nonneg (by norm_num : (0:ℝ)≤4) (by linarith : 0≤1-p))).trans (mul_le_mul_of_nonneg_right hK hS)).trans_eq (by
      unfold N
      ring)

end
end JSP960.CriticalQuery.Predictable

