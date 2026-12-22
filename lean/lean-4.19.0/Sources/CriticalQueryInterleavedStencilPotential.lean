module

public import CriticalQueryLiftedCountDisintegration
public import CriticalQueryIdealPrivateWalks
@[expose] public section

/-! Interleaved positive probes on a fixed lifted count list. At each
fine reveal one active connector factor may advance; all other
factors remain fixed or start with potential at most their previous
inactive value 1. Multiplicative testing therefore does not require
that actual path labels or unused reveals be independent. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

theorem positive_read_potential_one_step (K : FiniteLaw X)
    (before : I→ℝ) (after : X→I→ℝ) (i : I)
    (hb : ∀ j,0≤before j) (ha : ∀ x j,0≤after x j)
    (hKeep : ∀ x j,j≠i→after x j≤before j)
    (hOne : pathMean K (fun x=>after x i)≤before i) :
    pathMean K (fun x=>∏ j,after x j)≤∏ j,before j := by
  let Q := ∏ j∈(univ : Finset I).erase i,before j
  have hQ : 0≤Q := prod_nonneg (fun j _=>hb j)
  have hPoint (x : X) : (∏ j,after x j)≤after x i*Q := by
    rw [←mul_prod_erase _ _ (mem_univ i)]
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _=>ha x j)
      (fun j hj=>hKeep x j (mem_erase.mp hj).1)) (ha x i)
  unfold pathMean at *
  calc
    _ ≤ ∑ x,K.mass x*(after x i*Q) :=
      sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (hPoint x) (K.nonneg x))
    _ = (∑ x,K.mass x*after x i)*Q := by simp only [←mul_assoc,sum_mul]
    _ ≤ before i*Q := mul_le_mul_of_nonneg_right hOne hQ
    _ = _ := mul_prod_erase _ _ (mem_univ i)

omit [Fintype I] [DecidableEq I] in
theorem pathMean_final_positive_potential (K : List X→FiniteLaw X) (Φ : List X→ℝ)
    (hStep : ∀ h,pathMean (K h) (fun z=>Φ (z::h))≤Φ h)
    (n : ℕ) (h : List X) :
    pathMean (pathLaw K h n) (fun w=>Φ (finalHistory n h w))≤Φ h := by
  induction n generalizing h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>Φ h)≤Φ h
    simp [pathMean,nilLaw]
  | succ n ih =>
    change pathMean (join (K h) (fun x=>pathLaw K (x::h) n))
      (fun w=>Φ (finalHistory n (w.1::h) w.2))≤Φ h
    rw [pathMean_join_exact]
    exact (sum_le_sum (fun x _=>mul_le_mul_of_nonneg_left (ih (x::h)) ((K h).nonneg x))).trans
      (hStep h)

theorem interleaved_stencil_product (K : List X→FiniteLaw X)
    (F : List X→I→ℝ) (who : List X→I)
    (hn : ∀ h i,0≤F h i)
    (hKeep : ∀ h x i,i≠who h→F (x::h) i≤F h i)
    (hOne : ∀ h,pathMean (K h) (fun x=>F (x::h) (who h))≤F h (who h))
    (n : ℕ) (h : List X) :
    pathMean (pathLaw K h n) (fun w=>∏ i,F (finalHistory n h w) i)≤∏ i,F h i :=
  pathMean_final_positive_potential K (fun h=>∏ i,F h i)
    (fun h=>positive_read_potential_one_step (K h) (F h) (fun x=>F (x::h))
      (who h) (hn h) (fun x=>hn (x::h)) (hKeep h) (hOne h)) n h

#print axioms interleaved_stencil_product
end
end JSP960.CriticalQuery.Predictable

