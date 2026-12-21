module

public import ZigzagRepairNextMasks
@[expose] public section

/-! A complete finite assembly for a single type of larger matching.
The distance term occurs only against the absolute mean margin. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

open Witness
variable {I : Type} [Fintype I] {G : Graph n} {K g m L x : ℕ} {room : Block n → Prop}
  {θ β ε η δ C D R : ℝ} {upper : Bool}

def nearby (U : Block n) (V : I → Block n) (c : I → ℝ) :=
  ∑ j, c j * exp (-2.1 * ((U \ V j).card:ℝ))

def chargeLong (P : Finset (Block n)) (b : ℕ) (D R : ℝ) :=
  (P.card+1:ℝ) * exp (slotExponent b D) *
    (discount (points P) b + R / expectedPartitions b P)

theorem large_average (P : Finset (Block n)) (U : Block n) (V : I → Block n)
    (c : I → ℝ) (mass : ∑ i, c i = 1) (dist : nearby U V c ≤ R) :
    ∑ i, c i * largeBound P b 0 D (U \ V i).card ≤ chargeLong P b D R := by
  let K := (P.card+1:ℝ) * exp (slotExponent b D)
  have eq : ∑ i, c i * largeBound P b 0 D (U \ V i).card =
      K * (discount (points P) b + nearby U V c / expectedPartitions b P) := by
    unfold nearby largeBound longFactor K
    simp only [pow_zero,one_mul,mul_add,sum_add_distrib,←sum_mul,mass]
    rw [sum_div,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by ring)
  rw [eq]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_right dist
    (expectedPartitions_pos _ _).le) _) (by unfold K; positivity)

set_option maxHeartbeats 1200000 in
theorem Budget.of_profiles (a : I → Trial G b K room)
    (weights : ∀ i σ, (a i).w σ = patchWeight (a i).V (b-1) θ β)
    (c : I → ℝ) (nn : ∀ i, 0 ≤ c i) (mass : ∑ i, c i = 1)
    (geom : Geometry n (b-1) g m D) (slot : SlotScale (b-1) m D)
    (wide : Wide (b-1:ℕ) x)
    (shape : ∀ i, Shape (a i).P (b-1) g)
    (profile : ∀ i, Profile (a i).P (b-1) upper)
    (sub : ∀ i, ∀ A ∈ (a i).P, A ⊆ (a i).V)
    (size : ∀ i, (a i).V.card = x) (vol : ∀ i, points (a i).P = x)
    (same : ∀ i j u, (classes (a i).P u).card = (classes (a j).P u).card)
    (cut : (x:ℝ)/(16*(↑(b-1):ℝ)) + 2*D^5*(↑(b-1):ℝ) ≤ L)
    (A : ∀ i, (a i).Site → Graph n → Prop)
    (ht : 0 ≤ θ) (hp : 0 ≤ β) (hc : 0 ≤ C)
    (cap : ∀ i σ X, A i σ X → patchDensity ((a i).blocksAt σ) (a i).V (b-1) θ β X ≤
      C * 2^(internal ((a i).blocksAt σ)).card)
    (first : ∀ i σ, 1-ε ≤ finiteMean (clipped ((a i).blocksAt σ) (a i).V (b-1) θ β (A i σ)))
    (short : ∀ i j, ∀ Ω : (a i).Site → (a j).Site → Prop,
      (∀ σ τ, Ω σ τ → sparseSide (a j).V ((a i).blocksAt σ) (a j).P (b-1) L τ) →
      (∀ σ τ, Ω σ τ → sparseSide (a i).V ((a j).blocksAt τ) (a i).P (b-1) L σ) →
      (a i).shortCost (a j) θ β (fun σ => univ.filter (Ω σ)) ≤ 1+η)
    (dist : ∀ i, nearby (a i).V (fun j => (a j).V) c ≤ R)
    (long : ∀ i, C * chargeLong (a i).P (b-1) D R ≤ δ) :
    Budget G b K room (2*(ε+4/D)+(η+δ)) := by
  refine Budget.of_placements a weights c nn mass
    (fun i σ X => A i σ X ∧ Witness.Good ((a i).blocksAt σ) (b-1) g m D X)
    (fun i j σ => univ.filter ((a i).closePairs (a j) m D σ))
    (fun i j σ => univ.filter ((a i).farPairs (a j) m D σ))
    ht hp hc (fun i σ X h => cap i σ X h.1)
    (fun i j => (a i).masks (a j) (shape i) (shape j) slot _ _) ?_ ?_ ?_
  · intro i σ
    refine le_trans ?_ (keep_loss (a i).V (b-1) ht hp geom ((shape i).moved σ.symm) (A i σ))
    rw [←sub_sub]
    exact sub_le_sub (first i σ) le_rfl
  · intro i j
    have f := (a i).close_sparse (a j) (shape i) (shape j) slot (L:=L)
      (by rw [size]; exact cut)
    exact short i j _ (fun σ τ h => (f σ τ h).1) (fun σ τ h => (f σ τ h).2)
  intro i
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) (long i)
  refine le_trans ?_ (large_average _ _ _ _ mass (dist i))
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    ((a i).longCost_bound (a j) (shape i) (shape j) slot (profile i)
      (by rw [vol]; exact wide) (sub i) (sub j) ((size i).trans (vol i).symm)
      ((size j).trans (vol i).symm) (same i j)) (nn j)

#print axioms Budget.of_profiles

end Response.Zigzag.Replica.FibreRepair
