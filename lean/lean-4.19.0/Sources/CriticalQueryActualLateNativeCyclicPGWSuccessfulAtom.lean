module

public import CriticalQueryActualLateNativeCyclicPGWQualifiedReplay
public import CriticalQueryActualLateNativeCyclicPGWRootChartCode
public import CriticalQueryActualLateNativeReferenceForestAtomPGWProfileUnique
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

private theorem native_canonical_seed_sum {r L : ℕ} (j : Fin L→Fin r) :
    (nativeCyclicCanonicalSeedList (fun l=>some (j l))).sum=∑ l,(l.val+4)*(j l).val := by
  simp [nativeCyclicCanonicalSeedList,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
    List.sum_replicate_nat,Nat.mul_comm]

set_option maxHeartbeats 14000000 in
/-- Successful finite clipped Poisson--GW key mass, after cancellation of
ring orientations, exchangeable equal-length rings, and child orders. -/
theorem native_pgw_canonical_success_atom {r W T L : ℕ} (μ : ℝ) (hμ : 0≤μ)
    (hr : 0<r) (C : NativeLabelledCycleBlock r) :
    (nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C) ≤
      Real.exp (-(∑ l : Fin L,nativeCyclicLengthIntensity μ l)-μ*C.1.card)*
      μ^C.1.card/(r.descFactorial C.1.card:ℝ) := by
  by_cases hp : 0<(nativeCyclicCanonicalPgwWithFailure r W T L μ hμ).mass (some C)
  · obtain ⟨j,_,hRowPos,hUni⟩ := native_pgw_recognized_common_seed_fibre μ hμ C hp
    let u : Fin L→Option (Fin r) := fun l=>some (j l)
    have hs : nativeCyclicCanonicalSeedLegal u T := by
      by_contra h
      change 0<(nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C) at hRowPos
      unfold nativeCyclicCanonicalPgwKernel at hRowPos
      dsimp only at hRowPos
      rw [if_neg h] at hRowPos
      simp [dummy] at hRowPos
    have hR : C.1.card≤r := by simpa using card_le_univ C.1
    letI : Fintype (Fin C.1.card↪Fin r) := Fintype.ofFinite _
    letI : Nonempty (Fin C.1.card↪Fin r) := ⟨Fin.castLEEmb hR⟩
    let X := NativePgwQualifiedTape (W:=W) (T:=T) u C
    have he := native_pgw_canonical_atom_labelled_path (W:=W) μ hμ u hs C
    have hNon : Nonempty X := by
      by_contra h0
      change 0<(nativeCyclicCanonicalPgwKernel r W T L μ hμ u).mass (some C) at hRowPos
      rw [he] at hRowPos
      unfold eventProb at hRowPos
      have hz : (∑ z, if nativePgwQualifiedPlacement u C z.1 z.2 then
          (join (pathLaw (forestPlantedVisibleKernel (nativeCyclicCanonicalSeedList u).sum W μ hμ) [] T)
            (fun _=>uniformFinite (Fin C.1.card↪Fin r))).mass z else 0)=0 := by
        apply sum_eq_zero
        intro z _
        exact if_neg (fun h=>h0 ⟨(⟨z,h⟩ : X)⟩)
      rw [hz] at hRowPos
      exact (lt_irrefl _ hRowPos)
    let base := Classical.choice hNon
    let d : Fin r := ⟨0,hr⟩
    let F := nativePgwQualifiedGraphChart (W:=W) (T:=T) u C
    obtain ⟨D,hRoots,hLen,hCnt,hComplete⟩ := native_pgw_qualified_common_replay u C d base
    obtain ⟨code,hCode⟩ := native_pgw_chart_root_code j d X F base
      (fun z=>(native_pgw_qualified_chart_data u C z).1)
    have hOrder (x y : X) (h : code x=code y) : (D x).roots=(D y).roots := by
      rw [hRoots x,hRoots y]
      exact hCode x y h
    have hRow := native_pgw_canonical_row_of_replay_data μ hμ u hs C (F base).children
      (nativePgwSeedOrderCode (fun l=>(j l).val)) D code hLen hCnt hOrder hComplete
    have ht : (∑ l : Fin L,(l.val+4)*(j l).val)≤C.1.card := by
      have h := (F base).hD.1
      have hf := native_pgw_qualified_chart_data u C base
      rw [hf.1,hf.2.2.1,native_canonical_seed_sum j] at h
      exact h
    exact native_cyclic_pgw_atom_of_recognized_fibre μ hμ C j ht hUni
      (by simpa only [u,native_canonical_seed_sum j] using hRow)
  · exact (le_of_not_gt hp).trans (by positivity)

#print axioms native_pgw_canonical_success_atom
end
end JSP960.CriticalQuery.FixedSample
