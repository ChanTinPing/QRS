module

public import TrueFourCyclePrefixSignedGradientActual
public import TerminalDegreePhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive JSP960.CriticalQuery.FixedSample
open scoped BigOperators Classical
noncomputable section

theorem prefixAdjacency_row (G : Graph) {N : ℕ}
    (hnd : G.Nodup) (hc : Canonical G) (hV : ∀ e∈G,e.2<N) (u : Fin N) :
    (∑ x, prefixAdjacency G u x) = (degree G u.val:ℝ) := by
  have hS : degreeSite (degreePhysicalGraph N G) u =
      univ.filter (fun x : Fin N => u≠x ∧ canonicalEdge u.val x.val ∈ G) := by
    ext x
    rw [degree_physical_site_iff]
    simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]
    rfl
  rw [←degree_physical_row_exact G hnd hc hV u,hS,←sum_boole]
  rfl

theorem prefixAdjacency_actual_centered_offdiag (G : Graph) {N i : ℕ}
    (hnd : G.Nodup) (hc : Canonical G) (hV : ∀ e∈G,e.2<N)
    (hGood : ¬degreeGateThinMovingBad N i G) {δ : ℝ}
    (hδ : bflSignedWeight lateDegreeThinM 1 0 * sharedBFLζ N lateDegreeThinM lateDegreeThinGamma i ≤ δ)
    (hp : 0≤sharedBFLp N i)
    (hDeg : ∀ u : Fin N, |(degree G u.val:ℝ)-((N:ℝ)-1)*sharedBFLp N i|
      ≤δ*(N:ℝ)*sharedBFLp N i)
    {u v : Fin N} (hUV : u≠v) :
    |signedSquare (signedCenter (prefixAdjacency G) (sharedBFLp N i)) u v| ≤
      3*δ*(N:ℝ)*(sharedBFLp N i)^2+2*sharedBFLp N i := by
  have hCode : |signedSquare (prefixAdjacency G) u v - sharedBFLD N i|≤
      δ*sharedBFLD N i := by
    rw [prefixAdjacency_square G hUV]
    exact (le_of_not_gt (fun h => hGood ⟨u,v,hUV,h⟩)).trans
      (mul_le_mul_of_nonneg_right hδ (by unfold sharedBFLD; positivity))
  have h1 : |(∑ x, prefixAdjacency G u x) - ((Fintype.card (Fin N):ℝ)-1)*sharedBFLp N i|
      ≤δ*(Fintype.card (Fin N):ℝ)*sharedBFLp N i := by
    simpa [prefixAdjacency_row G hnd hc hV u] using hDeg u
  have h2 : |(∑ x, prefixAdjacency G x v) - ((Fintype.card (Fin N):ℝ)-1)*sharedBFLp N i|
      ≤δ*(Fintype.card (Fin N):ℝ)*sharedBFLp N i := by
    simp_rw [prefixAdjacency_symm G _ v]
    simpa [prefixAdjacency_row G hnd hc hV v] using hDeg v
  simpa using signedSquare_centered_offdiag (prefixAdjacency G) (sharedBFLp N i) hUV hp
    (by simpa [sharedBFLD,mul_assoc] using hCode) h1 h2 (by unfold prefixAdjacency; split <;> norm_num)

#print axioms prefixAdjacency_actual_centered_offdiag
end
end JSP960.TrueFourCycle
