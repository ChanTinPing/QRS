module

public import SATTaggedTerms
@[expose] public section

/-! The positive coefficient part pays curvature. For the leftmost
interval the negative part also has a useful lower tangent. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def weighted : Nat → List Nat → List Nat
  | _, [] => []
  | i, v::L => i*v :: weighted (i+1) L

def slope (L : List Nat) := weighted 1 L.tail

theorem weighted_terms (L : List Nat) (n : Nat) (f : Nat → ℝ) :
    (∑ i ∈ range (weighted n L).length, coeff (weighted n L) i * f i) =
      ∑ i ∈ range L.length, coeff L i * ((n+i:Nat):ℝ) * f i := by
  induction L generalizing n f with
  | nil => simp [weighted]
  | cons a L ih =>
    rw [weighted,List.length_cons,List.length_cons,sum_range_succ',sum_range_succ']
    have h₁ (j : Nat) (b : Nat) (T : List Nat) : coeff (b::T) (j+1) = coeff T j := rfl
    have h₂ (b : Nat) (T : List Nat) : coeff (b::T) 0 = b := rfl
    simp only [h₁,h₂,Nat.cast_mul,Nat.add_zero]
    rw [ih (n+1) (fun j => f (j+1)),mul_comm (n:ℝ) (a:ℝ)]
    apply congrArg (· + (a:ℝ)*n*f 0)
    exact sum_congr rfl fun i _ => by rw [show n+1+i=n+(i+1) by omega]

theorem slope_terms (L : List Nat) (f : Nat → ℝ) :
    (∑ i ∈ range (slope L).length, coeff (slope L) i * f i) =
      ∑ i ∈ range L.length, coeff L i * (i:ℝ) * f (i-1) := by
  cases L with
  | nil => simp [slope,weighted]
  | cons a L =>
    rw [slope,List.tail_cons,weighted_terms,List.length_cons,sum_range_succ']
    have he (i : Nat) : coeff (a::L) (i+1) = coeff L i := rfl
    simp only [he,Nat.cast_zero,mul_zero,zero_mul,add_zero,Nat.add_sub_cancel]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]

theorem slope_eval (L : List Nat) (z : ℝ) :
    evalAt z (slope L) =
    ∑ i ∈ range L.length, coeff L i * (i:ℝ) * z^(i-1) := by
  rw [terms]
  exact slope_terms L (fun i => z^i)

theorem second_eval (L : List Nat) (z : ℝ) :
    evalAt z (slope (slope L)) =
    ∑ i ∈ range L.length, coeff L i * (i:ℝ) * ((i-1:Nat):ℝ) * z^(i-2) := by
  rw [slope_eval]
  have h := slope_terms L (fun i => (i:ℝ) * z^(i-1))
  simpa only [Nat.sub_sub, Nat.reduceAdd,mul_assoc] using h

#print axioms second_eval
end Response.SATSign.Tagged.Packing
