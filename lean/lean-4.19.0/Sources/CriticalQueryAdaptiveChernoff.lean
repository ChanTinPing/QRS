module

public import CriticalQueryPredictableHellinger
public import Mathlib.Analysis.Complex.Exponential
@[expose] public section

/-!
# Finite adaptive Chernoff on any deterministic processing interval
The kernel may use the full past. The increment is centered at the actual
conditional mean before each batch, including any extra root state.
Taking a union over deterministic intervals and test labels permits later
adaptive choices without conditioning on a random interval's endpoints.
-/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X I : Type*} [Fintype X] [Fintype I]

def score (d : List X → X → ℝ) (check : ℕ → Bool) :
    (n : ℕ) → ℕ → List X → Path X n → ℝ
  | 0,_,_,_ => 0
  | n+1,j,h,w =>
    (if check j then d h w.1 else 0) + score d check n (j+1) (w.1::h) w.2

def selectedCount (check : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,j => (if check j then 1 else 0) + selectedCount check n (j+1)

def pathMean (P : FiniteLaw X) (f : X → ℝ) : ℝ :=
  ∑ w, P.mass w*f w

theorem pathMean_selected_exp_le (K : List X → FiniteLaw X) (d : List X → X → ℝ)
    (check : ℕ → Bool) (θ c : ℝ)
    (hc : ∀ h, pathMean (K h) (fun x => Real.exp (θ*d h x)) ≤ Real.exp c)
    (n j : ℕ) (h : List X) :
    pathMean (pathLaw K h n) (fun w => Real.exp (θ*score d check n j h w)) ≤
      Real.exp (c*selectedCount check n j) := by
  induction n generalizing j h with
  | zero =>
    simp only [pathMean, score, mul_zero, Real.exp_zero, mul_one, (pathLaw K h 0).total,
      selectedCount, Nat.cast_zero, le_refl]
  | succ n ih =>
    let p := K h
    let A := fun x => Real.exp (θ * (if check j then d h x else 0))
    let C := Real.exp (c*selectedCount check n (j+1))
    have he : pathMean (pathLaw K h (n+1)) (fun w => Real.exp (θ*score d check (n+1) j h w)) =
        ∑ x, p.mass x*A x *
            pathMean (pathLaw K (x::h) n)
              (fun z => Real.exp (θ*score d check n (j+1) (x::h) z)) := by
      rw [pathMean,pathLaw]
      change (∑ w : X×Path X n, (join p (fun x => pathLaw K (x::h) n)).mass w *
        Real.exp (θ*score d check (n+1) j h w)) = _
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [pathMean,mul_sum]
      apply sum_congr rfl
      intro z _
      simp only [join,score,mul_add,Real.exp_add,p,A]
      ring
    have hAb : (∑ x, p.mass x*A x) ≤ Real.exp (if check j then c else 0) := by
      cases hcj : check j with
      | true => simpa only [hcj,ite_true,A,p,pathMean] using hc h
      | false => simp [hcj,A,p,(K h).total]
    rw [he]
    calc
      _ ≤ ∑ x, (p.mass x*A x)*C :=
        sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih (j+1) (x::h))
          (mul_nonneg (p.nonneg x) (Real.exp_nonneg _)))
      _ = (∑ x,p.mass x*A x) * C := by rw [sum_mul]
      _ ≤ Real.exp (if check j then c else 0)*C :=
        mul_le_mul_of_nonneg_right hAb (by positivity)
      _ = _ := by
        dsimp only [C]
        rw [← Real.exp_add,selectedCount,Nat.cast_add,mul_add]
        congr 1
        cases hb : check j <;> simp

def eventMass (P : FiniteLaw X) (ok : X → Prop) [DecidablePred ok] : ℝ :=
  ∑ w ∈ univ.filter ok, P.mass w

theorem eventMass_chernoff (p : FiniteLaw X) (f : X → ℝ) (θ s C : ℝ) (hθ : 0 ≤ θ)
    (hmgf : pathMean p (fun w => Real.exp (θ*f w)) ≤ Real.exp C) :
    eventMass p (fun w => s ≤ f w) ≤ Real.exp (C-θ*s) := by
  unfold eventMass
  have ht : (∑ w ∈ univ.filter (fun w => s ≤ f w), p.mass w) * Real.exp (θ*s) ≤ Real.exp C := by
    rw [sum_mul]
    apply le_trans _ hmgf
    unfold pathMean
    have h := sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun w => s ≤ f w) (univ : Finset X))
      (f := fun w => p.mass w * Real.exp (θ*f w))
      (fun w _ _ => mul_nonneg (p.nonneg w) (Real.exp_nonneg _))
    apply le_trans _ h
    exact sum_le_sum (fun w hw => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (mem_filter.mp hw).2 hθ)) (p.nonneg w))
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ht

theorem selected_chernoff (K : List X → FiniteLaw X) (d : List X → X → ℝ)
    (check : ℕ → Bool) (θ c s : ℝ) (hθ : 0 ≤ θ)
    (hc : ∀ h, pathMean (K h) (fun x => Real.exp (θ*d h x)) ≤ Real.exp c)
    (n j : ℕ) (h : List X) :
    eventMass (pathLaw K h n) (fun w => s ≤ score d check n j h w) ≤
      Real.exp (c*selectedCount check n j-θ*s) :=
  eventMass_chernoff _ _ _ _ _ hθ (pathMean_selected_exp_le K d check θ c hc n j h)

/-- Uniform control over all deterministic choices, before the test is
selected using the realized queue. This is an ordinary finite union bound. -/
theorem eventMass_exist_le (p : FiniteLaw X) (t : I → X → Prop)
    [∀ i, DecidablePred (t i)] :
    eventMass p (fun w => ∃ i, t i w) ≤ ∑ i, eventMass p (t i) := by
  classical
  simp only [eventMass,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases hw : ∃ i, t i w
  · obtain ⟨i,hi⟩ := hw
    have hh := single_le_sum (f := fun j : I => if t j w then p.mass w else 0)
       (s := univ) (fun j _ => ite_nonneg (p.nonneg w) le_rfl) (mem_univ i)
    simpa only [ite_eq_left hi,ite_eq_left (show ∃ j, t j w from ⟨i,hi⟩)] using hh
  · rw [ite_eq_right hw]
    exact sum_nonneg fun i _ => ite_nonneg (p.nonneg w) le_rfl

#print axioms pathMean_selected_exp_le
#print axioms selected_chernoff
#print axioms eventMass_exist_le
end
end JSP960.CriticalQuery.Predictable

