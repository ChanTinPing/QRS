module

public import CriticalQueryActualLateNativeQueryObservationScope
public import CriticalQueryActualLateNativeHoleUniformInjection
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

/-- The exact law when a uniform sample also discloses the ordered
vertices of its known host. Its second marginal is the ordinary
labelled-by-position sample used in the critical theorem. -/
def nativeRevealedSampleLaw {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k : ℕ) [Fintype (Fin k↪↥U)] [DecidableEq (Fin k↪↥U)] [Nonempty (Fin k↪↥U)] :
    FiniteLaw ((Fin k↪↥U)×Finset (Fin k×Fin k)) :=
  mapLaw (uniformFinite (Fin k↪↥U)) (fun adj=> (adj,nativeInjectionPairs G U k adj))

theorem native_revealed_sample_label_marginal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (hk : k≤U.card) (d : V)
    [Fintype (Fin k↪↥U)] [DecidableEq (Fin k↪↥U)] [Nonempty (Fin k↪↥U)] :
    mapLaw (nativeRevealedSampleLaw G U k) Prod.snd=nativeHostHoleLabelledLaw G U k hk d := by
  rw [nativeRevealedSampleLaw,mapLaw_composite,native_labelled_hole_is_uniform_injection]

theorem native_revealed_uniform_sample_critical_tv_lower {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ)
    [Fintype (Fin k↪↥U)] [DecidableEq (Fin k↪↥U)] [Nonempty (Fin k↪↥U)]
    (q : ℝ) (hq : 0<q) (h1 : q<1) (hh : q≤1/2)
    (hc : (1:ℝ)/2≤(k:ℝ)*q) (hc' : (k:ℝ)*q≤3/2) :
    1-3*Real.exp (-((k:ℝ)-1)/4)≤
      halfMassL1 (nativeRevealedSampleLaw G U k)
        (join (uniformFinite (Fin k↪↥U)) (fun _=>nativeERResidualOrdinalLaw k q hq h1)) :=
  native_revealed_labels_critical_tv_lower (uniformFinite (Fin k↪↥U)) k
    (nativeInjectionPairs G U k) q hq h1 hh hc hc'

#print axioms native_revealed_sample_label_marginal
#print axioms native_revealed_uniform_sample_critical_tv_lower
end
end JSP960.CriticalQuery.FixedSample

