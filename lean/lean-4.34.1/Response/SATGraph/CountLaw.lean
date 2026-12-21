module

public import Response.SATGraph.Mask
public import Response.SATGraph.Reserve
@[expose] public section

/-!
# One law at each target size

The repair can delete its marked requests and the addition can use the
same base plus twice as many fresh requests. The target size uses a
single iid sample. Equality below holds for every kernel on words and
counts, not just for its entropy.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph

variable {I J X W Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype X] [Fintype W] [Fintype Y]

def rearrange (e : I ≃ J) : (I → X) ≃ (J → X) where
  toFun v := v ∘ e.symm
  invFun u := u ∘ e
  left_inv _ := by ext; simp
  right_inv _ := by ext; simp

theorem iid_reindex (e : I ≃ J) (q : Probe.Law X) (F : (J → X) → ℝ) :
    avg (iid q J) F = avg (iid q I) (fun v => F (v ∘ e.symm)) := by
  unfold avg
  rw [← Equiv.sum_comp (rearrange (X:=X) e)]
  apply sum_congr rfl
  intro v _
  exact congrArg (· * F (v ∘ e.symm)) (Equiv.prod_comp e.symm (fun i => q.w (v i)))

def juxtapose (I J X : Type) : ((I → X) × (J → X)) ≃ (I ⊕ J → X) where
  toFun p := Sum.elim p.1 p.2
  invFun z := (z ∘ Sum.inl,z ∘ Sum.inr)
  left_inv _ := rfl
  right_inv _ := by ext i; cases i <;> rfl

theorem iid_split (q : Probe.Law X) (F : (I ⊕ J → X) → ℝ) :
    avg (iid q (I ⊕ J)) F = avg (iid q I) (fun v =>
      avg (iid q J) (fun u => F (Sum.elim v u))) := by
  unfold avg
  rw [← Equiv.sum_comp (juxtapose I J X),Fintype.sum_prod_type]
  simp only [mul_sum,iid,Fintype.prod_sum_type,mul_assoc]
  rfl

theorem pile_split (p : Probe.Law X) (m h : ℕ) (G : Counts X → ℝ) :
    avg (iid p (Fin (m+h))) (fun z => G (pile z)) =
      avg (iid p (Fin m)) (fun u => avg (iid p (Fin h))
        (fun v => G (pile u + pile v))) := by
  rw [iid_reindex finSumFinEquiv, iid_split]
  apply congrArg (avg _)
  funext u
  apply congrArg (avg _)
  funext v
  apply congrArg G
  funext a
  exact (pile_congr (Sum.elim u v) _ a finSumFinEquiv
    (by intro i; simp)).trans (pile_join u v a)

def target (τ : Probe.Law W) (p : Probe.Law X) (k : ℕ)
    (K : W → Counts X → Probe.Law Y) :=
  mix (joint τ (fun _ => iid p (Fin k))) (fun z => K z.1 (pile z.2))

theorem target_cloud [DecidableEq X] (τ : Probe.Law W) (p : Probe.Law X) (m h : ℕ)
    (K : W → Counts X → Probe.Law Y) :
    mix (context (iid p (Fin h)) τ p m) (cloudy m K (fun _ v => List.ofFn v)) =
      target τ p (m+h) K := by
  apply law_ext
  intro F
  simp only [context,cloudy,target,avg_mix,avg_joint,pile_vector]
  apply congrArg (avg _)
  funext w
  rw [Probe.swap]
  exact (pile_split p m h (fun d => avg (K w d) F)).symm

theorem target_orders (τ : Probe.Law W) (p : Probe.Law X) (m h : ℕ)
    (K : W → Counts X → Probe.Law Y) :
    target τ p (m+h) K =
      mix (joint τ (fun _ => iid p (Fin m ⊕ Fin h))) (fun z => K z.1 (pile z.2)) := by
  apply law_ext
  intro F
  simp only [target,avg_mix,avg_joint]
  apply congrArg (avg _)
  funext w
  rw [iid_reindex finSumFinEquiv]
  apply congrArg (avg _)
  funext a
  rw [show pile (a ∘ finSumFinEquiv.symm) = pile a from
    funext (fun b => pile_congr _ _ b finSumFinEquiv (by intro i; simp))]

theorem iid_prefix (p : Probe.Law X) (I J : Type) [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] :
    push (iid p (I ⊕ J)) (fun v => v ∘ Sum.inl) = iid p I := by
  apply law_ext
  intro F
  rw [avg_push,iid_split]
  apply congrArg (avg _)
  funext v
  exact avg_const _ (F v)

end Response.SATGraph
