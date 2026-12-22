module

public import CriticalQueryActualLateNativeHoleUniformInjection
public import Mathlib.Logic.Equiv.Fintype
@[expose] public section

/-! The exact true-host part of padding a smaller query to a tuned
critical size. Restriction of a uniform injection is uniform, for
any predetermined injection of ordinal positions. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
open scoped Classical
noncomputable section

theorem native_uniform_injection_restrict
    {I J V : Type*} [Fintype I] [Fintype V] [Fintype (I↪V)] [Fintype (J↪V)]
    [Nonempty (I↪V)] [Nonempty (J↪V)] [DecidableEq (I↪V)] (emb : I↪J) :
    mapLaw (uniformFinite (J↪V)) (fun f=>emb.trans f)=uniformFinite (I↪V) := by
  classical
  apply uniform_map_from_fibre_permutations
  intro a b
  let e := a.toEquivRange.symm.trans b.toEquivRange
  let σ := e.extendSubtype
  have hσ (i : I) : σ (a i)=b i := by
    have h : a i∈Set.range a := ⟨i,rfl⟩
    rw [Equiv.extendSubtype_apply_of_mem e (a i) h]
    change (b (a.toEquivRange.symm ⟨a i,h⟩))=b i
    exact congrArg b (a.toEquivRange.symm_apply_apply i)
  refine ⟨permuteOrderedLabels σ,fun f=>?_⟩
  constructor
  · intro h
    ext i
    apply σ.injective
    exact (congrArg (fun g : I↪V=>g i) h).trans (hσ i).symm
  · intro h
    ext i
    exact (congrArg σ (congrArg (fun g : I↪V=>g i) h)).trans (hσ i)

private theorem mem_enumeration_pairs_restrict {I W : Type*} [Fintype I]
    [DecidableEq I] [DecidableEq W] (f : I → W) (E : Finset (W × W)) (z : I × I) :
    z ∈ readEnumerationPairs f E ↔ (f z.1, f z.2) ∈ E :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem native_labelled_host_restriction_exact
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k r : ℕ}
    (hk : k≤U.card) (hr : r≤U.card) (d : V) (emb : Fin k↪Fin r)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)] :
    mapLaw (nativeHostHoleLabelledLaw G U r hr d) (readEnumerationPairs emb)=
      nativeHostHoleLabelledLaw G U k hk d := by
  classical
  rw [native_labelled_hole_is_uniform_injection,native_labelled_hole_is_uniform_injection,
    ←native_uniform_injection_restrict emb,mapLaw_composite,mapLaw_composite]
  apply congrArg (mapLaw (uniformFinite (Fin r↪↥U)))
  funext e
  ext uv
  simp only [nativeInjectionPairs,mem_enumeration_pairs_restrict]
  rfl

#print axioms native_labelled_host_restriction_exact
end
end JSP960.CriticalQuery.FixedSample

