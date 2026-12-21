module

public import ZigzagRepairNextSplit
@[expose] public section

/-! The sparse estimate is per ordered pair of matchings. The large
contribution is conditional on the first matching and is allowed to be
large at an individual second matching. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {I : Type} [Fintype I] {G : Graph n} {K : ℕ} {room : Block n → Prop}
  {θ β ε η δ C : ℝ}

theorem Budget.of_placements (a : I → Trial G b K room)
    (weights : ∀ i σ, (a i).w σ = patchWeight (a i).V (b-1) θ β)
    (c : I → ℝ) (nn : ∀ i, 0 ≤ c i) (mass : ∑ i, c i = 1)
    (A : ∀ i, (a i).Site → Graph n → Prop)
    (Ω Λ : ∀ i j, (a i).Site → Finset (a j).Site)
    (ht : 0 ≤ θ) (hp : 0 ≤ β) (hc : 0 ≤ C)
    (cap : ∀ i σ X, A i σ X → patchDensity ((a i).blocksAt σ) (a i).V (b-1) θ β X ≤
      C * 2^(internal ((a i).blocksAt σ)).card)
    (pair : ∀ i j, (a i).compatible (a j) (A i) (A j) (Ω i j) (Λ i j))
    (first : ∀ i σ, 1-ε ≤ finiteMean (clipped ((a i).blocksAt σ) (a i).V (b-1) θ β (A i σ)))
    (short : ∀ i j, (a i).shortCost (a j) θ β (Ω i j) ≤ 1+η)
    (long : ∀ i, C * (∑ j, c j * (a i).longCost (a j) (Λ i j)) ≤ δ) :
    Budget G b K room (2*ε+(η+δ)) := by
  let z i := (a i).retained θ β (A i)
  let cost i j := finiteMean (fun X => z i X * z j X)
  have row (i : I) : (∑ j, c j * cost i j) ≤ 1+(η+δ) := by
    calc
      _ ≤ ∑ j, c j * ((1+η) + C * (a i).longCost (a j) (Λ i j)) := by
        refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (nn j)
        exact ((a i).retained_pair (a j) _ _ _ _ (pair i j) ht hp hc (cap j)).trans
          (add_le_add_left (short i j) _)
      _ = 1+η + C * (∑ j, c j * (a i).longCost (a j) (Λ i j)) := by
        simp only [mul_add,sum_add_distrib,← sum_mul,mass,one_mul]
        rw [mul_sum]
        exact congrArg ((1+η) + ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
      _ ≤ _ := by linarith only [long i]
  refine Budget.of_moments a c z nn mass
    (fun i => (a i).retained_le (weights i) (A i))
    (fun i => (a i).retained_nn θ β (A i))
    (fun i => (a i).retained_first _ (first i)) ?_
  calc
    _ = ∑ i, c i * (∑ j, c j * cost i j) := by simp only [cost,mul_assoc,mul_sum]
    _ ≤ ∑ i, c i * (1+(η+δ)) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (nn i)
    _ = _ := by rw [← sum_mul,mass,one_mul]

theorem Trial.shortCost_le (a d : Trial G b K room) {x : ℕ}
    (hx : a.V.card = x) (hx' : d.V.card = x) (Ω : a.Site → d.Site → Prop)
    (h : (∑ σ, ∑ τ ∈ univ.filter (Ω σ),
      doubleMass (a.blocksAt σ) (d.blocksAt τ) a.V d.V (b-1) θ β /
        (singleMass (a.blocksAt σ) a.V (b-1) θ β * singleMass (d.blocksAt τ) d.V (b-1) θ β)) ≤
        (1+η) * ((x.factorial:ℝ)^2)) :
    a.shortCost d θ β (fun σ => univ.filter (Ω σ)) ≤ 1+η := by
  unfold Trial.shortCost
  apply (div_le_iff₀ (by positivity)).mpr
  rw [hx,hx',← sq]
  exact h

#print axioms Budget.of_placements

end Response.Zigzag.Replica.FibreRepair
