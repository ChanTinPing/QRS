module

public import BookPrivateCavitySameMC4PhysicalBias
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

def fixedStartHostWalk (N : V→Finset V) : ℕ→V→Finset (List V)
  | 0,x => {[x]}
  | k+1,x => (N x).biUnion (fun y => (fixedStartHostWalk N k y).image (List.cons x))

theorem fixedStartHostWalk_count (N : V→Finset V) (d : ℕ) (hD : ∀ x,(N x).card≤d) (k : ℕ) :
    ∀ x,(fixedStartHostWalk N k x).card≤d^k := by
  induction k with
  | zero =>
      intro x
      simp [fixedStartHostWalk]
  | succ k h =>
      intro x
      simp only [fixedStartHostWalk]
      calc
        _ ≤ ∑ y∈N x,((fixedStartHostWalk N k y).image (List.cons x)).card := Finset.card_biUnion_le
        _ ≤ ∑ _∈N x,d^k := Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (h y)
        _ ≤ _ := by
          simp only [Finset.sum_const,nsmul_eq_mul,pow_succ]
          rw [Nat.mul_comm]
          exact Nat.mul_le_mul_left _ (hD x)

variable [Fintype V]

def allHostWalk (N : V→Finset V) (k : ℕ) : Finset (List V) :=
  Finset.univ.biUnion (fixedStartHostWalk N k)

theorem allHostWalk_count (N : V→Finset V) (d : ℕ) (hD : ∀ x,(N x).card≤d) (k : ℕ) :
    (allHostWalk N k).card≤Fintype.card V*d^k := by
  unfold allHostWalk
  calc
    _ ≤ ∑ x : V,(fixedStartHostWalk N k x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : V,d^k := Finset.sum_le_sum fun x _ => fixedStartHostWalk_count N d hD k x
    _ = _ := by simp

def rootedColoredPath (N : V→Finset V) (k : ℕ) : Finset (List V×Bool) :=
  ((allHostWalk N k).filter List.Nodup) ×ˢ Finset.univ

theorem rootedColoredPath_count (N : V→Finset V) (d : ℕ) (hD : ∀ x,(N x).card≤d) (k : ℕ) :
    (rootedColoredPath N k).card≤2*Fintype.card V*d^k := by
  unfold rootedColoredPath
  rw [Finset.card_product]
  simp only [Finset.card_univ,Fintype.card_bool]
  simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
    Nat.mul_le_mul_right 2 ((Finset.card_filter_le _ _).trans (allHostWalk_count N d hD k))

theorem rootedColoredPath_budget (N : V→Finset V) (d : ℕ) (hD : ∀ x,(N x).card≤d) (k : ℕ)
    (w : List V × Bool → ℝ) (C ζ β : ℝ) (hC : 0≤C) (hζ₀ : 0≤ζ)
    (hβ : (d:ℝ)*ζ≤β) (hw : ∀ s∈rootedColoredPath N k,w s≤C*ζ^(k+1)) :
    (∑ s∈rootedColoredPath N k,w s)≤2*C*(Fintype.card V:ℝ)*ζ*β^k := by
  have hc : ((rootedColoredPath N k).card:ℝ) ≤ 2*(Fintype.card V:ℝ)*(d:ℝ)^k := by
    exact_mod_cast rootedColoredPath_count N d hD k
  calc
    _ ≤ ∑ _∈rootedColoredPath N k,C*ζ^(k+1) := Finset.sum_le_sum hw
    _ ≤ (2*(Fintype.card V:ℝ)*(d:ℝ)^k)*(C*ζ^(k+1)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 2*C*(Fintype.card V:ℝ)*ζ*((d:ℝ)*ζ)^k := by rw [mul_pow,pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hβ k) (by positivity)

end JSP960.BookPrivateCavity.SameM
