module

public import ZigzagHighMarkedTerm
public import ZigzagHighPairRatio
public import Mathlib.Logic.Equiv.Prod
@[expose] public section

/-! The two-mark graph average is the product moment of the actual
individually integrated proper weights. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue

def singleVertexMarkMass {x : ℕ} (r : ℝ) (ω : Fin x → Bool) : ℝ := ∏ v, vertexMarkMass r (ω v)

theorem vertexMarkMean_pair {x : ℕ} (r : ℝ) (F H : (Fin x → Bool) → ℝ) :
    markMean (vertexMarkProductMass r) (fun a => F (fun v => (a v).1)*H (fun v => (a v).2)) =
      markMean (singleVertexMarkMass r) F*markMean (singleVertexMarkMass r) H := by
  let e := (Equiv.arrowProdEquivProdArrow (Fin x) (fun _ => Bool) (fun _ => Bool)).symm
  unfold markMean
  have h := Fintype.sum_equiv e (fun p =>
    vertexMarkProductMass r (e p)*(F (fun v => (e p v).1)*H (fun v => (e p v).2)))
    (fun a => vertexMarkProductMass r a*(F (fun v => (a v).1)*H (fun v => (a v).2))) (fun _ => rfl)
  rw [← h,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  change vertexMarkProductMass r (fun v => (t v,u v))*(F t*H u) = _
  simp only [vertexMarkProductMass,pairMarkMass,prod_mul_distrib,singleVertexMarkMass]
  ring

def integratedHighWeight {x b k : ℕ} (P : Finset (Block x)) (T : ℝ) (G : Graph x) : ℝ :=
  markMean (singleVertexMarkMass (4*b))
    (fun ω => (highMarkedTerm (b:=b) k P T (fun v => (ω v,ω v)) true).weight (fun U => inside U.val) G)

theorem highMarkedTerm_side {x b : ℕ} (k : ℕ) (P : Finset (Block x)) (T : ℝ)
    (a : Fin x → Bool × Bool) (s : Bool) :
    highMarkedTerm (b:=b) k P T a s =
      highMarkedTerm (b:=b) k P T (fun v => (if s then (a v).1 else (a v).2,if s then (a v).1 else (a v).2)) true := by
  let a' (v : Fin x) := (if s then (a v).1 else (a v).2, if s then (a v).1 else (a v).2)
  change highMarkedTerm (b:=b) k P T a s = highMarkedTerm (b:=b) k P T a' true
  have z : highLabelProb b (topTilt x k b) a s = highLabelProb b (topTilt x k b) a' true := by
    cases s <;> rfl
  have h : highLabelPenalty b (topTilt x k b) a s = highLabelPenalty b (topTilt x k b) a' true := by
    funext U
    unfold highLabelPenalty
    rw [z]
  unfold highMarkedTerm
  dsimp only
  rw [z,h]

theorem highPairGraphAverage_integrated {x b k : ℕ} (P Q : Finset (Block x)) (T : ℝ) :
    highPairGraphAverage (b:=b) (k:=k) P Q T =
      finiteMean (fun G => integratedHighWeight (b:=b) (k:=k) P T G*integratedHighWeight (b:=b) (k:=k) Q T G) := by
  unfold highPairGraphAverage
  simp_rw [← highMarkedTerm_pair_mean]
  have eq (G : Graph x) :
      markMean (vertexMarkProductMass (4*b)) (fun a =>
        (highMarkedTerm (b:=b) k P T a true).weight (fun U => inside U.val) G *
        (highMarkedTerm (b:=b) k Q T a false).weight (fun U => inside U.val) G) =
      integratedHighWeight (b:=b) (k:=k) P T G*integratedHighWeight (b:=b) (k:=k) Q T G := by
    unfold integratedHighWeight
    rw [← vertexMarkMean_pair]
    unfold markMean
    refine sum_congr rfl fun a _ => ?_
    dsimp only
    rw [highMarkedTerm_side k P T a true,highMarkedTerm_side k Q T a false]
    simp only [ite_true,ite_false,Bool.false_eq_true]
  simp_rw [← eq]
  unfold markMean finiteMean
  simp only [mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]

end Response.Zigzag.Replica.FibreRepair
