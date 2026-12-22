module

public import CriticalQueryShortPieceExpectSimp
@[expose] public section

/-! A short independent tree started with mass ≤a at any label has
every vertex marginal ≤a C^|piece| when its transition's column sum
is at most C. This is the uniform 1/n input for isolated marked roles. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem finite_indicator_coordinate_mass (Q : FiniteLaw V) (z : V) :
    pathMean Q (fun x=>if x=z then (1:ℝ) else 0)=Q.mass z := by
  unfold pathMean
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

theorem finite_map_coordinate_mass_as_mean {X : Type*} [Fintype X]
    (Q : FiniteLaw X) (f : X→V) (z : V) :
    (mapLaw Q f).mass z=pathMean Q (fun x=>if f x=z then (1:ℝ) else 0) := by
  unfold pathMean
  simp only [mul_ite,mul_one,mul_zero,mapLaw,pushMass]

theorem short_piece_every_marginal_bound
    (d : V) (U : FiniteLaw V) (P : V→FiniteLaw V) (a C : ℝ) (ha : 0≤a) (hC : 1≤C)
    (hU : ∀ x,U.mass x≤a) (hCol : ∀ y,(∑ x,(P x).mass y)≤C)
    (n : ℕ) (pa : Fin n→Option (Fin n)) (hP : ∀ i j,pa i=some j→j < i)
    (i : Fin n) (z : V) :
    (mapLaw (shortPieceLaw d U P pa hP) (fun v=>v i)).mass z≤a*C^n := by
  induction n generalizing z with
  | zero => exact i.elim0
  | succ m ih =>
    let pa' := shortenedParent pa
    let hP' := shortenedParent_earlier pa hP
    let Q := shortPieceLaw d U P pa' hP'
    have hCm : 0≤C^m := pow_nonneg (by linarith only [hC]) _
    have hStep : a*C^m≤a*C^(m+1) := by
      rw [pow_succ,←mul_assoc]
      exact le_mul_of_one_le_right (mul_nonneg ha hCm) hC
    rw [finite_map_coordinate_mass_as_mean,short_piece_expectation_snoc]
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Fin.snoc_last]
      simp_rw [finite_indicator_coordinate_mass]
      cases hpa : pa (Fin.last m) with
      | none =>
        simp only [shortPieceKernel,hpa]
        have hh : pathMean Q (fun _=>U.mass z)=U.mass z := by
          simp only [pathMean,←sum_mul,Q.total,one_mul]
        rw [hh]
        exact (hU z).trans ((by
          have hh := one_le_pow₀ hC (n:=m)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hh ha : a≤a*C^m).trans hStep)
      | some j =>
        have hj : j.val < m := hP _ _ hpa
        let j' : Fin m := ⟨j.val,hj⟩
        have hj' : j=j'.castSucc := rfl
        simp only [shortPieceKernel,hpa,hj',Fin.snoc_castSucc]
        have hPush : pathMean Q (fun u=>(P (u j')).mass z)=
            pathMean (mapLaw Q (fun u=>u j')) (fun x=>(P x).mass z) :=
          (pathMean_mapLaw Q (fun u=>u j') (fun x=>(P x).mass z)).symm
        rw [hPush]
        unfold pathMean
        calc
          _≤∑ x,(a*C^m)*(P x).mass z := sum_le_sum (fun x _=>
            mul_le_mul_of_nonneg_right (ih pa' hP' j' x) ((P x).nonneg z))
          _≤_ := by
            rw [←mul_sum,pow_succ,←mul_assoc]
            exact mul_le_mul_of_nonneg_left (hCol z) (mul_nonneg ha hCm)
    · simp only [Fin.snoc_castSucc]
      have hh (u : Fin m→V) :
          pathMean (shortPieceKernel U P pa (Fin.snoc (α:=fun _=>V) u d) (Fin.last m))
            (fun _=>if u j=z then (1:ℝ) else 0)=if u j=z then 1 else 0 := by
        simp only [pathMean,←sum_mul,FiniteLaw.total,one_mul]
      simp_rw [hh]
      rw [←finite_map_coordinate_mass_as_mean]
      exact (ih pa' hP' j z).trans hStep

#print axioms short_piece_every_marginal_bound
end
end JSP960.CriticalQuery.Predictable
