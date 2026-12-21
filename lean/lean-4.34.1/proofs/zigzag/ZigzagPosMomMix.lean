module

public import ZigzagPosMomChoose
@[expose] public section

/-! Integrating the retained marks after taking the cut. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ} {P Q : Finset (Block x)} {T Θ r ε : ℝ}

def dup (a : Fin x → Bool) (v : Fin x) := (a v,a v)

def selectTerm (b k : ℕ) (P : Finset (Block x)) (T : ℝ) (a : Fin x → Bool) (G : Graph x) :=
  if Good b k (dup a) true then (highMarkedTerm (b:=b) k P T (dup a) true).weight sets G else 0

def mix (b k : ℕ) (P : Finset (Block x)) (T : ℝ) (G : Graph x) :=
  markMean (singleVertexMarkMass (4*b)) (fun a => selectTerm b k P T a G)

theorem mix_bounds (hb : 0 < b) (k : ℕ) (P : Finset (Block x)) (T : ℝ) (G : Graph x) :
    0 ≤ mix b k P T G ∧ mix b k P T G ≤ integratedHighWeight (b:=b) (k:=k) P T G := by
  have nn (a : Fin x → Bool) : 0 ≤ singleVertexMarkMass (4*b) a :=
    prod_nonneg fun _ _ => (vertexMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  unfold mix integratedHighWeight markMean
  constructor
  · refine sum_nonneg fun a _ => mul_nonneg (nn a) ?_
    simp only [selectTerm]
    split
    · exact MarkedTerm.weight_nonneg ..
    exact le_rfl
  refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (nn a)
  simp only [selectTerm]
  split
  · exact le_rfl
  exact MarkedTerm.weight_nonneg ..

theorem exchange {A B : Type} [Fintype A] [Fintype B] (u : A → ℝ) (v : A → B → ℝ) (f : B → ℝ) :
    finiteMean (fun i => markMean u (fun a => v a i)*f i) =
      markMean u (fun a => finiteMean (fun i => v a i*f i)) := by
  unfold finiteMean markMean
  simp only [sum_mul,mul_assoc,mul_div_assoc,mul_sum,sum_div]
  rw [sum_comm]

theorem mix_lower (hb : 0 < b) (c : Choice x b k Θ r ε)
    (p : Shape P b k) (cap : |T| ≤ Θ) :
    (tail x b r-ε)*finiteMean (mix b k P T) ≤ finiteMean (gated b r (mix b k P T)) := by
  have nn (a : Fin x → Bool) : 0 ≤ singleVertexMarkMass (4*b) a :=
    prod_nonneg fun _ _ => (vertexMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  have one (a : Fin x → Bool) : (tail x b r-ε)*finiteMean (selectTerm b k P T a) ≤
      finiteMean (gated b r (selectTerm b k P T a)) := by
    by_cases g : Good b k (dup a) true
    · simpa only [gated,finiteMean,selectTerm,g,ite_true] using c.lower p cap g
    simp [gated,finiteMean,selectTerm,g]
  have y := exchange (singleVertexMarkMass (4*b)) (selectTerm b k P T)
  have v : finiteMean (mix b k P T) =
      markMean (singleVertexMarkMass (4*b)) (fun a => finiteMean (selectTerm b k P T a)) := by
    have m := y (fun _ => 1)
    simp only [mul_one] at m
    exact m
  rw [v]
  unfold gated mix
  rw [exchange]
  unfold markMean
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (one a) (nn a)

def cutPair (b k : ℕ) (P Q : Finset (Block x)) (T r : ℝ) :=
  finiteMean (gated b r (fun G => mix b k P T G*mix b k Q T G))

set_option maxHeartbeats 900000 in
theorem mix_pair (b k : ℕ) (P Q : Finset (Block x)) (T r : ℝ) :
    cutPair b k P Q T r = markMean (vertexMarkProductMass (4*b))
      (fun a => finiteMean (gated b r (fun G =>
        selectTerm b k P T (fun v => (a v).1) G * selectTerm b k Q T (fun v => (a v).2) G))) := by
  unfold cutPair gated mix
  simp_rw [← vertexMarkMean_pair]
  exact exchange (vertexMarkProductMass (4*b)) (fun (a : Fin x → Bool × Bool) (G : Graph x) => selectTerm b k P T (fun v => (a v).1) G *
    selectTerm b k Q T (fun v => (a v).2) G) (fun G => step r (Y b G))

theorem mix_upper (hb : 3 ≤ b) (ep : 0 < ε) (c : Choice x b k Θ r ε)
    (p : Shape P b k) (q : Shape Q b k) (cap : |T| ≤ Θ) :
    let R := internal P ∪ internal Q
    let B := (-(R.card:ℝ))*log 2-T*R.card+((ER.pairs x).card:ℝ)*T^2/2+ε
    cutPair b k P Q T r ≤ (tail x b r+2*ε)*(exp B*
      highMarkedMass (topBlocks P b ∪ topBlocks Q b) k b) := by
  intro R B
  have tn : 0 ≤ tail x b r := by
    rw [← plain_ev _ hb]
    exact (law_tail_bounds ..).1
  rw [mix_pair]
  unfold highMarkedMass markMean
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun a _ => ?_
  have nn : 0 ≤ vertexMarkProductMass (4*b) a :=
    prod_nonneg fun _ _ => (pairMarkMass_pos (by positivity : 0 < (4:ℝ)*b) _).le
  have eq : (tail x b r+2*ε)*(exp B*(vertexMarkProductMass (4*b) a*
      exp (highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a))) =
      vertexMarkProductMass (4*b) a*((tail x b r+2*ε)*exp (pairExponent b k P Q T a+ε)) := by
    rw [show pairExponent b k P Q T a+ε =
      B+highMarkedExponent (topBlocks P b ∪ topBlocks Q b) k b a by unfold pairExponent B R;ring,
      exp_add B]
    ring
  rw [eq]
  refine mul_le_mul_of_nonneg_left ?_ nn
  have pos : 0 ≤ (tail x b r+2*ε)*exp (pairExponent b k P Q T a+ε) := by positivity
  change finiteMean (gated b r (fun G =>
    selectTerm b k P T (fun v => (a v).1) G * selectTerm b k Q T (fun v => (a v).2) G)) ≤ _
  by_cases g : Good b k (dup (fun v => (a v).1)) true
  · by_cases w : Good b k (dup (fun v => (a v).2)) true
    · have u := c.upper (a:=a) p q cap g w
      unfold gated markedPair at u
      simp_rw [← MarkedTerm.weight_mul,highMarkedTerm_side k P T a true,
        highMarkedTerm_side k Q T a false] at u
      simp only [selectTerm,g,w,ite_true]
      exact u
    simpa only [gated,selectTerm,w,ite_false,mul_zero,zero_mul,finiteMean,sum_const_zero,zero_div]
      using pos
  simpa only [gated,selectTerm,g,ite_false,zero_mul,finiteMean,sum_const_zero,zero_div] using pos

#print axioms mix_upper
end CountGate

end Response.Zigzag.Replica.FibreRepair
