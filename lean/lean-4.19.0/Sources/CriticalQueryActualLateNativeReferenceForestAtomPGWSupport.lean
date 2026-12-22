module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWLegalKey
public import CriticalQueryActualLateNativeReferenceForestAtomPGWFailure0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference Filter
open scoped Classical Topology
noncomputable section

theorem native_pgw_pos_map_fibre {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (f : X→Y) (y : Y) (h : 0<(mapLaw P f).mass y) :
    ∃ x,f x=y ∧ 0<P.mass x := by
  by_contra h'
  have hz : (mapLaw P f).mass y=0 := by
    change (∑ x,if f x=y then P.mass x else 0)=0
    apply sum_eq_zero
    intro x _
    by_cases he : f x=y
    · have hn : ¬0<P.mass x := fun hp=>h' ⟨x,he,hp⟩
      rw [ite_eq_left he]
      exact le_antisymm (le_of_not_gt hn) (P.nonneg _)
    · exact ite_eq_right he
  rw [hz] at h
  exact (lt_irrefl _) h

theorem native_pgw_pos_kernel_fibre {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : FiniteLaw X) (K : X→FiniteLaw Y) (y : Y) (h : 0<(applyFiniteRandomKernel P K).mass y) :
    ∃ x,0<(K x).mass y := by
  obtain ⟨⟨x,z⟩,hZ,hW⟩ := native_pgw_pos_map_fibre (join P K) Prod.snd y h
  change z=y at hZ
  subst z
  change 0<P.mass x*(K x).mass y at hW
  by_contra! hh
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (P.nonneg x) (hh x))) hW

theorem native_cyclic_canonical_pgw_support (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ)
    (C : NativeLabelledCycleBlock r)
    (h : 0<(nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C)) :
    NativePGWGoodKey (nativePGWCatalog L) C ∧ C.1.card≤T := by
  unfold nativeCyclicCanonicalPgwWithFailure at h
  obtain ⟨u,hu⟩ := native_pgw_pos_kernel_fibre _ _ _ h
  by_cases hL : nativeCyclicCanonicalSeedLegal u T
  · rw [ite_eq_left hL] at hu
    obtain ⟨w,hw⟩ := native_pgw_pos_kernel_fibre _ _ _ hu
    by_cases hF : nativeCyclicCanonicalForestLegal r W T (nativeCyclicCanonicalSeedList u).sum w
    · rw [ite_eq_left hF] at hw
      obtain ⟨canvas,hc,hp⟩ := native_pgw_pos_map_fibre _ _ _ hw
      unfold forestPlantedCoreCanvasRelabel at hp
      obtain ⟨σ,hσ,_⟩ := native_pgw_pos_map_fibre _ _ _ hp
      obtain ⟨C',hC',hG,hT⟩ := native_pgw_canonical_legal_canvas_key u w hF σ
      rw [hσ,hc] at hC'
      obtain rfl := Option.some.inj hC'
      exact ⟨hG,hT⟩
    · rw [ite_eq_right hF] at hw
      simp [dummy] at hw
  · rw [ite_eq_right hL] at hu
    simp [dummy] at hu

theorem native_cyclic_canonical_pgw_good_failure (r W T L : ℕ) (μ : ℝ) (hμ : 0≤μ) :
    let Q := nativeCyclicCanonicalPgwWithFailure r W T L μ hμ
    failMass Q (fun x=>∃ C,x=some C ∧ NativePGWGoodKey (nativePGWCatalog L) C ∧ C.1.card≤T)≤
      eventProb Q (fun x=>x=none) := by
  intro Q
  rw [native_failMass_eq_eventProb]
  apply native_pgw_event_mono_on_positive
  intro x hp h
  cases x with
  | none => rfl
  | some C => exact (h ⟨C,rfl,native_cyclic_canonical_pgw_support r W T L μ hμ C hp⟩).elim

#print axioms native_cyclic_canonical_pgw_good_failure
end
end JSP960.CriticalQuery.FixedSample
