module

public import CriticalQueryActualLateNativeTailKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section

theorem native_remaining_relabel_is_absorbed
    {k r : ℕ} (h : k≤r) (P : Finset (Fin k×Fin k)) (Q : Finset (Fin (r-k)×Fin (r-k)))
    (σ : Equiv.Perm (Fin (r-k))) :
    uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h (Q.image (Prod.map σ σ)))=
      uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h Q) := by
  let e : Fin k ⊕ Fin (r-k) ≃ Fin r := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  have h' := congrArg (fun L=>mapLaw L (fun U=>U.image (Prod.map e e)))
    (residual_permuting_leaves_whole_relabel_invariant P Q σ)
  dsimp only at h'
  rw [uniformly_relabel_equivalence_transport,uniformly_relabel_equivalence_transport] at h'
  have h1 : (concatenateDisjointPairs P (Q.image (Prod.map σ σ))).image (Prod.map e e)=
      putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h (Q.image (Prod.map σ σ)) :=
    ordinal_splice_fin_transport h _ _
  have h2 : (concatenateDisjointPairs P Q).image (Prod.map e e)=
      putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h Q := ordinal_splice_fin_transport h _ _
  rw [h1,h2] at h'
  exact h'

theorem native_random_tail_roll_is_absorbed
    {k r : ℕ} (h : k≤r) (P : Finset (Fin k×Fin k)) (Q : Finset (Fin (r-k)×Fin (r-k))) :
    applyFiniteRandomKernel (uniformlyRelabelPairs Q)
      (fun B=>uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h B))=
      uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h Q) := by
  unfold applyFiniteRandomKernel
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw,pathMean_join_exact]
  change pathMean (uniformlyRelabelPairs Q)
    (fun B=>pathMean (uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h B)) f)=_
  unfold uniformlyRelabelPairs at ⊢
  rw [pathMean_mapLaw]
  have he : (fun σ : Equiv.Perm (Fin (r-k))=>
      pathMean (uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h (Q.image (Prod.map σ σ)))) f)
      =(fun _=>pathMean (uniformlyRelabelPairs (putFirstOrdinalPairs h P∪putRemainingOrdinalPairs h Q)) f) := by
    funext σ
    rw [native_remaining_relabel_is_absorbed h P Q σ]
  change pathMean (uniformFinite (Equiv.Perm (Fin (r-k)))) (fun σ=>
    pathMean (uniformlyRelabelPairs (putFirstOrdinalPairs h P∪
      putRemainingOrdinalPairs h (Q.image (Prod.map σ σ)))) f)=_
  rw [he,finite_path_mean_const]
  rfl

#print axioms native_random_tail_roll_is_absorbed
end
end JSP960.CriticalQuery.FixedSample
