module

public import CriticalQueryActualLateNativeHoleReadout
public import CriticalQueryTrueResidualForestActualUniformRetained
@[expose] public section

/-! The late-hole labelled kernel is precisely sampling a uniform
injective list of physical vertices and inspecting its ordered graph. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def nativeInjectionPairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (e : Fin k↪↥U) : Finset (Fin k×Fin k) :=
  readEnumerationPairs (Subtype.val ∘ e) (literalInducedPairs G U)

omit [Fintype V] in
theorem native_injection_pairs_relabel (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (e : Fin k↪↥U) (σ : Equiv.Perm (Fin k)) :
    (nativeInjectionPairs G U k e).image (Prod.map σ σ)=nativeInjectionPairs G U k (σ.symm.toEmbedding.trans e) := by
  have h := read_enumeration_permuted (Subtype.val ∘ e) (literalInducedPairs G U) σ.symm
  rw [Equiv.symm_symm] at h
  exact h.symm

omit [Fintype V] in
theorem native_uniform_injection_reparam (U : Finset V) (k : ℕ)
    [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)]
    (σ : Equiv.Perm (Fin k)) :
    mapLaw (uniformFinite (Fin k↪↥U)) (fun e=>σ.toEmbedding.trans e)=uniformFinite (Fin k↪↥U) := by
  classical
  apply uniform_map_from_fibre_permutations
  intro a b
  let τ : (Fin k↪↥U)≃(Fin k↪↥U) :=
    ⟨fun e=>σ.toEmbedding.trans e,fun e=>σ.symm.toEmbedding.trans e,
      fun e=>by ext i; exact congrArg (fun j=>(e j).val) (σ.apply_symm_apply i),
      fun e=>by ext i; exact congrArg (fun j=>(e j).val) (σ.symm_apply_apply i)⟩
  let r := (Equiv.swap (τ.symm a) (τ.symm b))
  refine ⟨r,fun e=>?_⟩
  have hu : r (τ.symm a)=τ.symm b := Equiv.swap_apply_left _ _
  change τ (r e)=b ↔ τ e=a
  calc
    τ (r e)=b ↔ r e=τ.symm b := τ.apply_eq_iff_eq_symm_apply
    _ ↔ r e=r (τ.symm a) := by rw [hu]
    _ ↔ e=τ.symm a := r.injective.eq_iff
    _ ↔ τ e=a := τ.apply_eq_iff_eq_symm_apply.symm

omit [Fintype V] in
theorem native_injection_image_card (U : Finset V) (k : ℕ) (e : Fin k↪↥U) :
    ((univ : Finset (Fin k)).image (Subtype.val ∘ e)).card=k := by
  have hi : Function.Injective (Subtype.val ∘ e) := Subtype.val_injective.comp e.injective
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]

omit [Fintype V] in
theorem native_injection_pairs_on_image (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) (e : Fin k↪↥U) (d : V) :
    let S := (univ : Finset (Fin k)).image (Subtype.val ∘ e)
    uniformlyRelabelPairs (nativeInjectionPairs G U k e)=uniformlyRelabelPairs (nativeOrdinalSamplePairs G k d S) := by
  let S := (univ : Finset (Fin k)).image (Subtype.val ∘ e)
  have hS (i : Fin k) : (e i).val∈S := mem_image_of_mem _ (mem_univ _)
  let f : Fin k≃↥S := Equiv.ofBijective (fun i=>⟨(e i).val,hS i⟩) ⟨fun i j h=>e.injective (Subtype.ext (congrArg (fun z : ↥S=>z.val) h)),by
    intro v
    obtain ⟨i,_,he⟩:=mem_image.mp v.property
    exact ⟨i,Subtype.ext he⟩⟩
  let g := nativeSampleEquiv S d k (native_injection_image_card U k e)
  have hE : nativeInjectionPairs G U k e=readEnumerationPairs (Subtype.val ∘ f) (literalInducedPairs G S) := by
    ext z
    obtain ⟨i,j⟩:=z
    have he (i : Fin k) : (f i).val=(e i).val := rfl
    unfold nativeInjectionPairs literalInducedPairs readEnumerationPairs
    simp only [Function.comp_apply,Prod.fst,Prod.snd,he,mem_filter,mem_product,mem_univ,true_and,hS,(e _).property]
  rw [hE,uniform_read_enumeration_independent S _ f g]
  rfl

set_option maxHeartbeats 1200000 in
theorem native_labelled_hole_is_uniform_injection
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (hk : k≤U.card)
    (d : V) [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)] :
    nativeHostHoleLabelledLaw G U k hk d=
      mapLaw (uniformFinite (Fin k↪↥U)) (nativeInjectionPairs G U k) := by
  classical
  let K := uniformFinite (Fin k↪↥U)
  let P := uniformFinite (Equiv.Perm (Fin k))
  let read := nativeInjectionPairs G U k
  let I := fun e : Fin k↪↥U=>(univ : Finset (Fin k)).image (Subtype.val ∘ e)
  apply finite_law_eq_of_path_means
  intro f
  have hSame (e : Fin k↪↥U) :
      pathMean (uniformlyRelabelPairs (read e)) f=
        pathMean P (fun σ=>f (read (σ.symm.toEmbedding.trans e))) := by
    unfold uniformlyRelabelPairs
    rw [pathMean_mapLaw]
    apply congrArg (pathMean P)
    funext σ
    exact congrArg f (native_injection_pairs_relabel G U k e σ)
  have hInside (σ : Equiv.Perm (Fin k)) :
      pathMean K (fun e=>f (read (σ.symm.toEmbedding.trans e)))=pathMean K (f ∘ read) := by
    have h := congrArg (fun Q=>pathMean Q (f ∘ read)) (native_uniform_injection_reparam U k σ.symm)
    dsimp only at h
    rw [pathMean_mapLaw] at h
    exact h
  calc
    _ = pathMean K (fun e=>pathMean (uniformlyRelabelPairs (read e)) f) := by
      unfold nativeHostHoleLabelledLaw nativeHostHoleOrdinalLaw
      rw [native_roll_closed_hole_mean,pathMean_mapLaw,pathMean_sliceLaw,←forest_injection_image_mean U k hk]
      apply congrArg (pathMean K)
      funext e
      exact congrArg (fun Q=>pathMean Q f) (native_injection_pairs_on_image G U k e d).symm
    _ = pathMean K (fun e=>pathMean P (fun σ=>f (read (σ.symm.toEmbedding.trans e)))) := by simp only [hSame]
    _ = pathMean P (fun σ=>pathMean K (fun e=>f (read (σ.symm.toEmbedding.trans e)))) := by
      unfold pathMean
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro e _
      ring
    _ = _ := by
      simp only [hInside,finite_path_mean_const]
      rw [pathMean_mapLaw]

#print axioms native_labelled_hole_is_uniform_injection
end
end JSP960.CriticalQuery.FixedSample
