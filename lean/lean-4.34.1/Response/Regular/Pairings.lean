module

public import Response.Regular.Missing
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
@[expose] public section

open Equiv
noncomputable section
namespace Response.Regular

variable {I A : Type*} [Fintype I] [DecidableEq A]

def histogram (w : I → A) (a : A) := Fintype.card {i // w i = a}

theorem histogram_comp (w : I → A) (σ : Perm I) : histogram (w ∘ σ) = histogram w := by
  funext a
  unfold histogram
  exact Fintype.card_congr
    { toFun := fun x => ⟨σ x.val,x.property⟩
      invFun := fun y => ⟨σ.symm y.val,by simpa using y.property⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }

theorem same_counts {v w : I → A} (h : histogram v = histogram w) :
    ∃ σ : Perm I, v ∘ σ = w := by
  let f := fun a => Fintype.equivOfCardEq
    (show Fintype.card {i // w i = a} = Fintype.card {i // v i = a} from
      congrFun h.symm a)
  refine ⟨((sigmaFiberEquiv w).symm.trans (sigmaCongrRight f)).trans
    (sigmaFiberEquiv v), ?_⟩
  funext i
  exact (f (w i) ⟨i,rfl⟩).property

variable [DecidableEq I] [Fintype A]

def weightedCount (p : (I → A) → ℝ) (h : A → ℕ) :=
  ∑ w, if histogram w = h then p w else 0

/-- Permuting the sockets uniformly samples the conditional orbit.
No division by a factorial of a zero count is needed. -/
theorem orbit_identity (p L : (I → A) → ℝ) (w : I → A)
    (inv : ∀ v (σ : Perm I), p (v ∘ σ) = p v) :
    weightedCount p (histogram w) * (∑ σ : Perm I, L (w ∘ σ)) =
    Fintype.card (Perm I) * weightedCount (fun v => p v * L v) (histogram w) := by
  have same (v : I → A) (h : histogram v = histogram w) :
      (∑ σ : Perm I, L (w ∘ σ)) = ∑ σ : Perm I, L (v ∘ σ) := by
    obtain ⟨τ,rfl⟩ := same_counts h
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Perm I => L (v ∘ σ))
  let f := fun v => if histogram v = histogram w then p v * L v else 0
  calc
    _ = ∑ v, ∑ σ : Perm I, f (v ∘ σ) := by
      unfold weightedCount
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      by_cases h : histogram v = histogram w
      · rw [same v h]
        simp only [f,histogram_comp,h,ite_true,inv,Finset.mul_sum]
      · simp [f,histogram_comp,h]
    _ = _ := by
      rw [Finset.sum_comm]
      have tot (σ : Perm I) : (∑ v, f (v ∘ σ)) = ∑ v, f v :=
        Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl A)) f
      simp only [tot,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rfl

section Edges
variable {E : Type*} [Fintype E] [DecidableEq E]

def iidWeight (p : A → ℝ) (v : E × Bool → A) := ∏ i, p (v i)
def edgeWeight (μ : A → A → ℝ) (v : E × Bool → A) :=
  ∏ e, μ (v (e,false)) (v (e,true))

theorem port_ratio (p : A → ℝ) (hp : ∀ a, 0 < p a) (μ : A → A → ℝ)
    (w : E × Bool → A) :
    (∑ σ : Perm (E × Bool),
      edgeWeight (fun a b => μ a b / (p a*p b)) (w ∘ σ)) /
      (Fintype.card (Perm (E × Bool)) : ℝ) =
    weightedCount (edgeWeight (E:=E) μ) (histogram w) /
      weightedCount (iidWeight (E:=E) p) (histogram w) := by
  have inv (v : E × Bool → A) (σ : Perm (E × Bool)) :
      iidWeight p (v ∘ σ) = iidWeight p v := Equiv.prod_comp σ (fun i => p (v i))
  have base : 0 < weightedCount (iidWeight (E:=E) p) (histogram w) := by
    have pos (v : E × Bool → A) : 0 < iidWeight p v :=
      Finset.prod_pos fun i _ => hp _
    apply Finset.sum_pos'
    · intro v _
      split
      · exact (pos v).le
      · exact le_rfl
    · exact ⟨w,Finset.mem_univ w,by simpa using pos w⟩
  have factor : (fun v : E × Bool → A =>
      iidWeight p v * edgeWeight (fun a b => μ a b / (p a*p b)) v) = edgeWeight μ := by
    funext v
    unfold iidWeight edgeWeight
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    simp only [Fintype.prod_bool]
    have h₁ := hp (v (e,true))
    have h₂ := hp (v (e,false))
    field_simp
  have eq := orbit_identity (iidWeight p) (edgeWeight (fun a b => μ a b / (p a*p b))) w inv
  rw [factor] at eq
  rw [div_eq_div_iff (by positivity) base.ne', mul_comm, eq, mul_comm]
end Edges
end Response.Regular
