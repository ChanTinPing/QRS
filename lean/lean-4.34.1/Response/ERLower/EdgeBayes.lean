module

public import Response.ERLower.StarBayes
@[expose] public section

/-! The actual compatibility test at a paired edge has Bayes report
price V(P,P')/V(q,q'), with wildcard always legal. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

def hardMatch : Option (Fin k) → Option (Fin k) → ℝ
  | some a, some b => if a=b then 1 else 0
  | _, _ => 0

def edgeCompatibility (x : Fin 2 → Option (Fin k)) : ℝ := 1-hardMatch (x 0) (x 1)

def compatibility (p q : Letter k) : ℝ := 1-∑ a,p.p a*q.p a

theorem tensor_two {X : Type} [Fintype X] (m : Fin 2→Probe.Law X) (f : X → X → ℝ) :
    avg (tensor m) (fun x => f (x 0) (x 1)) = avg (m 0) (fun x => avg (m 1) (f x)) := by
  rw [tensor_cons]
  apply congrArg (avg (m 0))
  funext v
  change avg (tensor fun i : Fin 1 => m i.succ) (fun x => f v (x 0))=_
  rw [tensor_cons]
  simp only [Fin.cons_zero,avg_const]
  rfl

theorem hardMatch_atom (m : Probe.Law (Option (Fin k))) (a : Fin k) :
    avg m (hardMatch (some a))=m.w (some a) := by
  unfold avg
  rw [Fintype.sum_option]
  simp only [hardMatch,mul_zero,zero_add,mul_ite,mul_one,← eq_comm]
  simp

theorem edge_compatibility_nn (x : Fin 2 → Option (Fin k)) : 0≤edgeCompatibility x := by
  unfold edgeCompatibility
  cases x 0 <;> cases x 1 <;> simp only [hardMatch] <;> (try split_ifs) <;> norm_num

theorem actual_edge_valid (m : Fin 2 → Probe.Law (Option (Fin k))) :
    avg (tensor m) edgeCompatibility = compatibility (lawLetter (m 0)) (lawLetter (m 1)) := by
  unfold edgeCompatibility compatibility
  rw [tensor_two m (fun a b => 1-hardMatch a b)]
  simp only [avg_sub,avg_const,lawLetter]
  congr 1
  change avg (m 0) (fun x => avg (m 1) (hardMatch x))=_
  change (∑ x,(m 0).w x*avg (m 1) (hardMatch x)) = _
  rw [Fintype.sum_option]
  have hr : avg (m 1) (hardMatch none)=0 := avg_const _ _
  rw [hr,mul_zero,zero_add]
  simp_rw [hardMatch_atom]

theorem edge_valid_report (m : Fin 2 → Probe.Law (Option (Fin k))) {Y : Type} [Fintype Y]
    (K : Fin 2 → Option (Fin k) → Probe.Law Y) (y : Fin 2 → Y)
    (hZ : 0<avg (tensor m) edgeCompatibility)
    (hy : 0<(mixedLaw (tensor m) (independentReports K)).w y) :
    (mixedLaw (reweight (tensor m) edgeCompatibility edge_compatibility_nn hZ) (independentReports K)).w y =
      (∏ i,(mixedLaw (m i) (K i)).w (y i))*
        compatibility (lawLetter (bayesReport (m 0) (K 0) (y 0))) (lawLetter (bayesReport (m 1) (K 1) (y 1)))/
        compatibility (lawLetter (m 0)) (lawLetter (m 1)) := by
  rw [product_legal_report_likelihood m K _ _ hZ y hy,actual_edge_valid,actual_edge_valid]

end Response.ERLower

#print axioms Response.ERLower.edge_valid_report
