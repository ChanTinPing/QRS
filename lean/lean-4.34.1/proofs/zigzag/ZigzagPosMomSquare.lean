module

public import ZigzagPosMomBackMean
public import ZigzagPosMomDiagonal
@[expose] public section

/-! Integrated marked square with one count tilt undone. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k f : ℕ} {P : Finset (Block x)} {T L : ℝ}

def pairBase (x f : ℕ) (T : ℝ) :=
  (-(f:ℝ))*log 2-T*f+((ER.pairs x).card:ℝ)*T^2/2+1

set_option maxHeartbeats 1000000 in
theorem square_integral (hb : 0 < b) (pf : (internal P).card = f)
    (one : ∀ {a : Fin x → Bool × Bool}, Good b k a true → Good b k a false →
      let m := markedPair b k P P T a
      finiteMean (fun G => m.weight sets G*undo b k G) ≤
        exp L*exp (pairExponent b k P P T a+1)) :
    finiteMean (fun G => (mix b k P T G)^2*undo b k G) ≤
      exp L*(exp (pairBase x f T)*highMarkedMass (topBlocks P b) k b) := by
  let B := pairBase x f T
  let v (a : Fin x → Bool × Bool) (G : Graph x) :=
    selectTerm b k P T (fun i => (a i).1) G * selectTerm b k P T (fun i => (a i).2) G
  have rep (G : Graph x) : (mix b k P T G)^2 =
      markMean (vertexMarkProductMass (4*b)) (fun a => v a G) := by
    rw [sq,mix,← vertexMarkMean_pair]
  simp_rw [rep]
  rw [exchange]
  unfold highMarkedMass markMean
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have nn : 0 ≤ vertexMarkProductMass (4*b) a :=
    prod_nonneg fun _ _ => (pairMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  have eq : exp L*(exp B*(vertexMarkProductMass (4*b) a*
      exp (highMarkedExponent (topBlocks P b) k b a))) =
      vertexMarkProductMass (4*b) a*(exp L*exp (pairExponent b k P P T a+1)) := by
    have e : pairExponent b k P P T a+1 = B+highMarkedExponent (topBlocks P b) k b a := by
      unfold pairExponent B pairBase
      simp only [Finset.union_self,pf]
      ring
    rw [e,exp_add B]
    ring
  change _ ≤ exp L*(exp B*(vertexMarkProductMass (4*b) a*
      exp (highMarkedExponent (topBlocks P b) k b a)))
  rw [eq]
  refine mul_le_mul_of_nonneg_left ?_ nn
  have pos : 0 ≤ exp L*exp (pairExponent b k P P T a+1) := by positivity
  change finiteMean (fun G => v a G*undo b k G) ≤ _
  by_cases g : Good b k (dup (fun v => (a v).1)) true
  · by_cases w : Good b k (dup (fun v => (a v).2)) true
    · have u := one (a:=a) g w
      unfold markedPair at u
      simp_rw [← MarkedTerm.weight_mul,highMarkedTerm_side k P T a true,
        highMarkedTerm_side k P T a false] at u
      simp only [v,selectTerm,g,w,ite_true]
      exact u
    simpa only [v,selectTerm,w,ite_false,mul_zero,zero_mul,finiteMean,sum_const_zero,zero_div]
      using pos
  simpa only [v,selectTerm,g,ite_false,zero_mul,finiteMean,sum_const_zero,zero_div] using pos

theorem pairBase_le (x f : ℕ) :
    pairBase x f (rawTilt x f) ≤ edgeExponent x f (rawTilt x f)+
      ((x:ℝ)^2*(rawTilt x f)^2+1) := by
  let T := rawTilt x f
  have t : 0 ≤ T := by unfold T rawTilt; positivity
  unfold pairBase edgeExponent
  linarith only [mul_le_mul_of_nonneg_right (pair_count_upper x) (sq_nonneg T),
    mul_nonneg t (Nat.cast_nonneg (α:=ℝ) f),mul_nonneg (sq_nonneg (x:ℝ)) (sq_nonneg T)]

#print axioms square_integral
end CountGate

end Response.Zigzag.Replica.FibreRepair
