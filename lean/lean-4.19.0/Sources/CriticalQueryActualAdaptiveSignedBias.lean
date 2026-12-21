module

public import CriticalQueryActualLateReferenceDrift
public import CriticalQueryLiftedDriftError
public import CriticalQueryActualExactQuota
@[expose] public section

/-! Conditional score drift at the actual lift: current label offspring
follow the physical fresh-neighbor slice; their prescribed count is
centered at p_G·(r-known), not conditioned on a future count path. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nominal_count_mean_after_population_loss
    (N D : ℝ) (r k : ℕ) (hN : 1<N) (hD : 0≤D) (hk : k≤r) (μ E : ℝ)
    (h : |μ-((r-k:ℕ):ℝ)*(D/(N-1))|≤E) :
    |μ-(r:ℝ)/N*D|≤E+(k:ℝ)*(D/(N-1))+((r:ℝ)*D)/(N*(N-1)) := by
  have hp : 0≤D/(N-1) := div_nonneg hD (by linarith)
  have hR : 0<N := by linarith
  have hden : 0<N-1 := by linarith
  let p := D/(N-1)
  have hEq : ((r-k:ℕ):ℝ)*p-(r:ℝ)/N*D=-(k:ℝ)*p+((r:ℝ)*D)/(N*(N-1)) := by
    rw [Nat.cast_sub hk]
    dsimp only [p]
    field_simp [hR.ne',hden.ne']
    ring
  have hE : |((r-k:ℕ):ℝ)*p-(r:ℝ)/N*D|≤(k:ℝ)*p+((r:ℝ)*D)/(N*(N-1)) := by
    rw [hEq]
    apply (abs_add_le _ _).trans_eq
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg hp,
      abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hD) (mul_nonneg hR.le hden.le))]
  have ht : |μ-(r:ℝ)/N*D|≤|μ-((r-k:ℕ):ℝ)*p|+
      |((r-k:ℕ):ℝ)*p-(r:ℝ)/N*D| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (μ-((r-k:ℕ):ℝ)*p)
      (((r-k:ℕ):ℝ)*p-(r:ℝ)/N*D)
  exact ht.trans ((add_le_add h hE).trans_eq (by ring))

theorem actual_adaptive_late_lift_signed_score_bias
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W r C : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V)) (x : V) (xs : List V)
    (hNow : (orderedFineCursor G T W h).state.queue.current=x::xs)
    (hRoom : (hostHits G x (orderedFineCursor G T W h).state.unseen).Nonempty)
    (hKnown : (ordinalFromCounts (h.map Prod.fst)).known≤r)
    (d : V) (D : ℝ) (hN : 1<(Fintype.card V:ℝ)) (hD : 0<D)
    (hp : 0<D/((Fintype.card V:ℝ)-1)) (hp1 : D/((Fintype.card V:ℝ)-1)<1)
    (hW : C≤W+2) (t b : ℝ) (ht : 0≤t) (hb : 0≤b)
    (f : V→ℝ) (hf : ∀ x,|f x|≤b) (hAl : physicalCountOrdinalAligned G T W d h) :
    let N : ℝ := Fintype.card V
    let p := D/(N-1)
    let p0 := (r:ℝ)/N
    let I := (ordinalFromCounts (h.map Prod.fst)).known
    let u := r-I
    let B := hostHits G x (orderedFineCursor G T W h).state.unseen
    let μ := liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r)
      (h.map Prod.fst))
    |μ/(B.card:ℝ)*scoreSum f B-hostStep G p0 f x|≤b*(
      (u:ℝ)*Real.exp ((u:ℝ)*p*(Real.exp t-1)-t*C)+(I:ℝ)*p+((r:ℝ)*D)/(N*(N-1))+
      p0*|(degreeReal G x)-D|+2*p0*(neighbors G x\B).card) := by
  dsimp only
  let N : ℝ := Fintype.card V
  let p := D/(N-1)
  let p0 := (r:ℝ)/N
  let I := (ordinalFromCounts (h.map Prod.fst)).known
  let u := r-I
  let B := hostHits G x (orderedFineCursor G T W h).state.unseen
  let μ := liftedPrescribedCountMean (cappedIntegerReference p hp hp1 C (literalReferenceRemaining r) (h.map Prod.fst))
  have hQueue : (ordinalFromCounts (h.map Prod.fst)).queue≠[] := by
    intro he
    have H := hAl.2
    rw [he,List.map_nil,active,hNow,List.cons_append] at H
    cases H
  have H := literal_reference_nonroot_mean W C r p hp hp1 (h.map Prod.fst) hQueue hW t ht
  have H' := nominal_count_mean_after_population_loss N D r I hN hD.le hKnown μ _ H
  have hSub : B⊆neighbors G x := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have hp0 : 0≤p0 := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hBias := lifted_score_drift_error f B (neighbors G x) hSub hRoom b p0 μ D hb hp0 hf
  change |μ/(B.card:ℝ)*scoreSum f B-hostStep G p0 f x|≤_
  rw [show hostStep G p0 f x=p0*scoreSum f (neighbors G x) from rfl]
  exact hBias.trans (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right H' _) _) hb)

#print axioms actual_adaptive_late_lift_signed_score_bias
end
end JSP960.CriticalQuery.FixedSample
