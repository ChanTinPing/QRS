module

public import CriticalQueryTrueResidualForestActualOriginalOmissionSup
public import CriticalQueryTrueResidualForestSpectralCompression
public import CriticalQueryTrueResidualForestSpectralTransfer
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample
open scoped Classical
noncomputable section
variable {V : Type*}

/-- No requirement that an original common hole retain half the
host; here the principal-submatrix compression is on the whole
physical hole, and its actual mean absorbs the centering change. -/
theorem forest_original_hole_spectral
    (H R : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hHR : H⊆R) (q L η : ℝ) (hH : 0<(H.card:ℝ))
    (hA : 0<forestActualMeanDegree H G) (hη : η≤1/2)
    (hSup : ∀ x∈H,|((H.filter (G.Adj x)).card:ℝ)/forestActualMeanDegree H G-1|≤η)
    (hOp : ∀ f : V→ℝ, (∑ x∈R,(forestKernelApply R (fun x y=>forestAdjMatrix G x y-q) f x)^2)≤
      L^2*(∑ x∈R,(f x)^2)) :
    let A := forestAdjMatrix G
    let D := forestActualMeanDegree H G
    let P := forestHostTransition H A
    let π := forestHostStationary H A
    ∀ f : V→ℝ,forestExpect H π (fun x=>(forestKernelApply H (fun x y=>P x y-π y) f x)^2)≤
       (12*(2*L/D)^2+30*η^2)*forestExpect H π (fun x=>(f x)^2) := by
  dsimp only
  let A := forestAdjMatrix G
  let D := forestActualMeanDegree H G
  have hCard (x : V) : forestHostDegree H A x=((H.filter (G.Adj x)).card:ℝ) :=
    forest_adj_degree_card H G x
  have hav : ∑ x∈H,forestHostDegree H A x=(H.card:ℝ)*D := by
    simp_rw [hCard]
    exact forest_hole_meanDegree_card G H hH
  have hη' (x : V) (hx : x∈H) : |1-forestHostDegree H A x/D|≤η := by
    rw [hCard,abs_sub_comm]
    exact hSup x hx
  have hMin (x : V) (hx : x∈H) : D/2≤forestHostDegree H A x := by
    have hm := (abs_le.mp (hη' x hx)).2
    have hm' : 1/2≤forestHostDegree H A x/D := by linarith
    have hl := (le_div_iff₀ hA).mp hm'
    linarith
  have hc := forest_signed_kernel_compression H R hHR (fun x y=>A x y-q) L hOp
  have hs := forest_signed_compressed_recenter H A q D L hA hH hav hc
  exact forest_host_spectral_transfer H A D (2*L/D) η hA hH hav hMin hη' hs

end
end JSP960.CriticalQuery.Predictable

