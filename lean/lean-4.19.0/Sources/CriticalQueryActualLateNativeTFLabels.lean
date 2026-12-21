module

public import CriticalQueryActualLateNativeReferenceCompletionTV
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_reference_roster_law_in_any_enumeration
    (R : Finset V) (k : ℕ) (e : Fin k↪V) (he : (univ : Finset (Fin k)).map e=R)
    (q : ℝ) (hq : 0<q) (hq' : q<1) :
    mapLaw (criticalReferenceTFLaw R q hq hq')
      (fun x=>readEnumerationPairs e (literalInducedPairs (referenceRosterGraph R x) R))=
      nativeERResidualOrdinalLaw k q hq hq' := by
  classical
  apply eqLaw_of_mass
  funext E
  let p := bitField (E:=Finset V) q hq.le hq'.le
  let A (x : Finset V→Bool) := readEnumerationPairs e (literalInducedPairs (referenceRosterGraph R x) R)
  have h := reference_roster_labelled_tf_common_conditional e univ q hq.le hq'.le (fun D=>D=E)
  dsimp only at h
  rw [he] at h
  have hA : (mapLaw (criticalReferenceTFLaw R q hq hq') A).mass E=
      eventProb p (fun x=>erTriangleFree R x∧A x=E)/eventProb p (erTriangleFree R) := by
    rw [←sum_singleton (f:=fun w=>(mapLaw (criticalReferenceTFLaw R q hq hq') A).mass w)]
    unfold mapLaw
    rw [eventMass_pushMass]
    unfold criticalReferenceTFLaw
    simpa only [Finset.mem_singleton] using masked_tilted_event_probability p (erTriangleFree R) (fun x=>A x=E)
  have hB := native_er_residual_ordinal_exact_mass k q hq hq' {E}
  simp only [sum_singleton,mem_singleton] at hB
  change (mapLaw (criticalReferenceTFLaw R q hq hq') A).mass E=_
  rw [hA,hB]
  exact h

theorem native_tf_law_invariant_under_every_permutation (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1)
    (σ : Equiv.Perm (Fin k)) :
    mapLaw (nativeERResidualOrdinalLaw k q hq hq') (fun E=>E.image (Prod.map σ σ))=
      nativeERResidualOrdinalLaw k q hq hq' := by
  let R : Finset (Fin k) := univ
  have he : (univ : Finset (Fin k)).map σ.symm.toEmbedding=R := by
    ext x
    constructor
    · intro _; exact mem_univ _
    · intro _; exact mem_map.mpr ⟨σ x,mem_univ _,σ.symm_apply_apply x⟩
  rw [nativeERResidualOrdinalLaw,map_comp_law]
  have h := native_reference_roster_law_in_any_enumeration R k σ.symm.toEmbedding he q hq hq'
  change _=_ at h
  refine Eq.trans ?_ h
  congr 1
  funext x
  let E := literalInducedPairs (referenceRosterGraph R x) R
  change E.image (Prod.map σ σ)=readEnumerationPairs σ.symm E
  have hid : readEnumerationPairs (id : Fin k→Fin k) E=E := by unfold readEnumerationPairs; simp [id]
  have hs := read_enumeration_equiv_image σ (id : Fin k→Fin k) E
  rw [hid] at hs
  exact hs.symm

theorem native_er_uniform_relabel_is_same_TF_law (k : ℕ) (q : ℝ) (hq : 0<q) (hq' : q<1) :
    nativeERResidualLabelledLaw k q hq hq'=nativeERResidualOrdinalLaw k q hq hq' := by
  let P := nativeERResidualOrdinalLaw k q hq hq'
  let S := uniformFinite (Equiv.Perm (Fin k))
  apply finite_law_eq_of_path_means
  intro f
  unfold nativeERResidualLabelledLaw
  rw [native_roll_closed_hole_mean]
  change pathMean P (fun E=>pathMean (uniformlyRelabelPairs E) f)=pathMean P f
  have h (E : Finset (Fin k×Fin k)) :
      pathMean (uniformlyRelabelPairs E) f=pathMean S (fun σ=>f (E.image (Prod.map σ σ))) := by
    unfold uniformlyRelabelPairs
    rw [pathMean_mapLaw]
    rfl
  simp_rw [h]
  have he : pathMean P (fun E=>pathMean S (fun σ=>f (E.image (Prod.map σ σ))))=
      pathMean S (fun σ=>pathMean P (fun E=>f (E.image (Prod.map σ σ)))) := by
    unfold pathMean
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    apply sum_congr rfl
    intro E _
    ring
  rw [he]
  have hMean (σ : Equiv.Perm (Fin k)) :
      pathMean P (fun E=>f (E.image (Prod.map σ σ)))=pathMean P f := by
    have hσ := native_tf_law_invariant_under_every_permutation k q hq hq' σ
    have hh := congrArg (fun U=>pathMean U f) hσ
    dsimp only at hh
    rw [pathMean_mapLaw] at hh
    exact hh
  simp only [hMean,finite_path_mean_const]

theorem native_reference_labelled_full_is_literal_TF (R : Finset V) (d : V)
    (q : ℝ) (hq : 0<q) (hq' : q<1) :
    nativeReferenceFullLabelledLaw R d q hq hq'=nativeERResidualOrdinalLaw R.card q hq hq' := by
  let e := nativeFinListEmbedding R.toList d (nodup_toList R) R.card (length_toList R)
  have he : (univ : Finset (Fin R.card)).map e=R := by
    unfold e
    rw [native_fin_list_embedding_image,toList_toFinset]
  have h := native_reference_roster_law_in_any_enumeration R R.card e he q hq hq'
  have hh := congrArg (fun P=>applyFiniteRandomKernel P uniformlyRelabelPairs) h
  dsimp only at hh
  change applyFiniteRandomKernel
      (mapLaw (criticalReferenceTFLaw R q hq hq') (fun x=>nativeOrdinalSamplePairs (referenceRosterGraph R x) R.card d R))
      uniformlyRelabelPairs=nativeERResidualLabelledLaw R.card q hq hq' at hh
  rw [native_er_uniform_relabel_is_same_TF_law] at hh
  refine Eq.trans ?_ hh
  unfold nativeReferenceFullLabelledLaw
  apply finite_law_eq_of_path_means
  intro f
  rw [native_roll_closed_hole_mean,native_roll_closed_hole_mean,pathMean_mapLaw]
  rfl

#print axioms native_reference_labelled_full_is_literal_TF
end
end JSP960.CriticalQuery.FixedSample
