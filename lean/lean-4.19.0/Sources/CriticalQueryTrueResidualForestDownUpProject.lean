module

public import CriticalQueryTrueResidualForestEdgeHeatBath
public import CriticalQueryTrueBatchKernel
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A] [DecidableEq A]

def downUpTripleWeight (p : FiniteLaw X) (D : X→FiniteLaw Y) (U : Y→FiniteLaw X)
    (x : X) (y : Y) (x' : X) : ℝ :=
  p.mass x*(D x).mass y*(U y).mass x'

omit [Fintype A] [DecidableEq A] in
theorem down_up_triple_weight_symmetric_of_bayes (p : FiniteLaw X) (b : FiniteLaw Y)
    (D : X→FiniteLaw Y) (U : Y→FiniteLaw X)
    (hBayes : ∀ x y,p.mass x*(D x).mass y=b.mass y*(U y).mass x)
    (x x' : X) (y : Y) :
    downUpTripleWeight p D U x y x'=downUpTripleWeight p D U x' y x := by
  unfold downUpTripleWeight
  rw [hBayes,hBayes]
  ring

/-- A reversible lift with a common deletion shadow transfers a down-up
Poincaré bound to the projected deletion energy. The factor 2 uses
exact upper-endpoint symmetry at the same shadow. -/
theorem forest_poincare_project_down_up (p : FiniteLaw X) (D : X→FiniteLaw Y) (U : Y→FiniteLaw X)
    (π : X→A) (σ : Y→A) (q : FiniteLaw A) (hμ : mapLaw p π=q)
    (m : ℝ) (hm : 0<m)
    (hSym : ∀ x y x',downUpTripleWeight p D U x y x'=downUpTripleWeight p D U x' y x)
    (hP : ∀ f : X→ℝ,finiteVariance p f≤
      (m/2)*∑ x,∑ y,∑ x',downUpTripleWeight p D U x y x'*(f x-f x')^2)
    (f R : A→ℝ)
    (hD : ∀ x,∑ y,(D x).mass y*(f (π x)-f (σ y))^2≤R (π x)/m) :
    finiteVariance q f≤2*∑ x,q.mass x*R x := by
  let W := downUpTripleWeight p D U
  let l := fun (x : X) (y : Y)=>(f (π x)-f (σ y))^2
  let B := ∑ x,∑ y,∑ x',W x y x'*l x y
  have hSwap : (∑ x,∑ y,∑ x',W x y x'*l x' y)=B := by
    unfold B
    calc
      _ = ∑ x,∑ x',∑ y,W x y x'*l x' y := sum_congr rfl (fun _ _=>sum_comm)
      _ = ∑ x,∑ x',∑ y,W x' y x*l x y := sum_comm
      _ = _ := by
        simp only [W,hSym]
        exact sum_congr rfl (fun _ _=>sum_comm)
  have hEnergy : (∑ x,∑ y,∑ x',W x y x'*(f (π x)-f (π x'))^2)≤4*B := by
    calc
      _ ≤ ∑ x,∑ y,∑ x',W x y x'*(2*l x y+2*l x' y) := by
        refine sum_le_sum (fun x _=>sum_le_sum (fun y _=>sum_le_sum (fun x' _=>?_)))
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (p.nonneg x) ((D x).nonneg y)) ((U y).nonneg x'))
        unfold l
        nlinarith only [sq_nonneg (f (π x)+f (π x')-2*f (σ y))]
      _ = _ := by
        have hDistrib (x x' : X) (y : Y) :
          W x y x'*(2*l x y+2*l x' y)=2*(W x y x'*l x y)+2*(W x y x'*l x' y) := by ring
        simp only [hDistrib,sum_add_distrib,←mul_sum,hSwap,B]
        ring
  have hB : B≤(∑ x,q.mass x*R x)/m := by
    have he (x : X) (y : Y) : (∑ x',W x y x'*l x y)=p.mass x*((D x).mass y*l x y) := by
      unfold W downUpTripleWeight
      simp_rw [show ∀ x',p.mass x*(D x).mass y*(U y).mass x'*l x y =
          (p.mass x*((D x).mass y*l x y))*(U y).mass x' from fun _=>by ring]
      rw [←mul_sum,(U y).total,mul_one]
    unfold B
    simp only [he,←mul_sum]
    calc
      _ ≤ ∑ x,p.mass x*(R (π x)/m) :=
        sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hD x) (p.nonneg x))
      _ = _ := by
        simp_rw [←mul_div_assoc]
        rw [←sum_div]
        congr 1
        have h := FixedSample.pathMean_mapLaw p π R
        rw [hμ] at h
        exact h.symm
  have hV : finiteVariance q f=finiteVariance p (f∘π) := by
    have h1 := FixedSample.pathMean_mapLaw p π f
    have h2 := FixedSample.pathMean_mapLaw p π (fun x=>(f x)^2)
    rw [hμ] at h1 h2
    unfold pathMean at h1 h2
    unfold finiteVariance
    rw [h1,h2]
    rfl
  have hQ := (hP (f∘π)).trans (mul_le_mul_of_nonneg_left hEnergy (by positivity))
  rw [←hV] at hQ
  have hFinal := mul_le_mul_of_nonneg_left hB (show 0≤2*m by positivity)
  have hIdent : 2*m*((∑ x,q.mass x*R x)/m)=2*∑ x,q.mass x*R x := by field_simp [hm.ne']; ring
  nlinarith only [hQ,hFinal,hIdent]
end
end JSP960.CriticalQuery.Predictable
