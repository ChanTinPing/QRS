module

public import TerminalDegreeLateEnergyRawC4Covariance
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators Classical
noncomputable section

def rawC4DensityBaseline (n p : ℝ) : ℝ :=
  n*(n-1)*p^2*((n^2+3*n+2)*p^2-(4*n+8)*p+4)/8

/-- Exact deterministic correction to unsigned four-cycles. The hypotheses
state the five elementary motif count identities for a triangle-free graph.
In particular the energy is the actual sum of squared deviations and R is the
signed neighboring-degree quadratic form, not an independent-edge proxy. -/
theorem C4_raw_centered_from_motif_counts {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (p U R : ℝ) :
    let n := (Fintype.card V:ℝ)
    let D := (n-1)*p
    let x := c4Adj01 A
    c4Quad (fun a b c d=>x a b*x b c*x c d) = n*D*(D-1)^2+2*(D-1)*U+R →
    c4Quad (fun a b c _=>x a b*x b c) = (n-3)*(n*D^2+U-n*D) →
    c4Quad (fun a b c d=>x a b*x c d) = (n*D)^2-4*(n*D^2+U)+2*n*D →
    c4Quad (fun a b _ _=>x a b) = (n-2)*(n-3)*n*D →
    c4Quad (fun _ _ _ _ : V=>1) = n*(n-1)*(n-2)*(n-3) →
    signedC4 (centeredAdjacency A p) =
      (c4Quad (fun a b c d=>x a b*x b c*x c d*x d a))/8 -
        rawC4DensityBaseline n p+(p-(n+3)*p^2/2)*U-p*R/2 := by
  intro n D x hP hW hB hE hEmpty
  have H := signedC4_exact_motif_polynomial A p
  change 8*signedC4 (centeredAdjacency A p)=
      c4Quad (fun a b c d=>x a b*x b c*x c d*x d a) -
      4*p*c4Quad (fun a b c d=>x a b*x b c*x c d) +
      p^2*(4*c4Quad (fun a b c _=>x a b*x b c)+
        2*c4Quad (fun a b c d=>x a b*x c d)) -
      4*p^3*c4Quad (fun a b _ _=>x a b)+p^4*c4Quad (fun _ _ _ _ : V=>1) at H
  rw [hP,hW,hB,hE,hEmpty] at H
  dsimp only [D] at H
  rw [show signedC4 (centeredAdjacency A p)=(8*signedC4 (centeredAdjacency A p))/8 by ring,H]
  unfold rawC4DensityBaseline
  ring

theorem raw_C4_baseline_gap_exact (n p : ℝ) :
    rawC4DensityBaseline n p - n*(n-1)*(n-2)*(n-3)*p^4/8 =
      -(n^3*p^3)/2 +
      (n^3-3*n^2/2+n/2)*p^4 + (n-n^2/2)*p^3+(n^2-n)*p^2/2 := by
  unfold rawC4DensityBaseline
  ring

#print axioms C4_raw_centered_from_motif_counts
#print axioms raw_C4_baseline_gap_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
