module

public import TrueFourCycleDriftTelescope
@[expose] public section

/-! Exact log-time linearization of the true/private marginal
difference. The root's ungated normalized error cancels, leaving
only its gated correction, the two neighboring ungated errors,
distinct-role products, and the physical three-root source. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def distinctThreeNonlinear (x y z : ℝ) : ℝ :=
  x*y + x*z + y*z + x*y*z

theorem triple_diagonal_cancellation (A B C a b c : ℝ) :
    (1+A) * ((1+B)*(1+C)) - (1+a) =
      b+c + (A-a)+(B-b)+(C-c) + distinctThreeNonlinear A B C := by
  unfold distinctThreeNonlinear
  ring

theorem true_private_logtime_drifts
    (S : Finset Offer) (g : Graph) (hg : g.Nodup) (hw : ∀ a ∈ S, Eligible g a)
    (hit : CutEdge g → CutFace S → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a))
    (hp : (physicalCatalog g S hw).pairedOnUnit hit) (e : CutEdge g)
    {D U : ℝ} (hD : 0 < D) (hU : U ∈ Ioo 0 (normalizedFinalTime D))
    (hnz : ∀ f, (physicalCatalog g S hw).survive hit f (thinTime D U) ≠ 0)
    (hm : ∀ (a : CutFace S) (f : CutEdge g),
      (physicalCatalog g S hw).omit hit f a (thinTime D U) ≠ 0) :
    let C := physicalCatalog g S hw
    let t := thinTime D U
    let m (f : CutEdge g) := C.survive hit f
    let z (f : CutEdge g) (x : ℝ) := rawResourceMarginal S g f.val x / m f x - 1
    let Z (a : CutFace S) (f : CutEdge g) :=
      rawResourceMarginal (S.erase a.val) g f.val t / C.omit hit f a t - 1
    HasDerivAt (fun u => z e (thinTime D u))
      ((-(∑ a ∈ C.offers e,
          let f := C.left e a
          let k := C.right e a
          privateOmittedTriple C hit e a t *
            (z f t + z k t + (Z a e - z e t) + (Z a f - z f t) + (Z a k - z k t) +
              distinctThreeNonlinear (Z a e) (Z a f) (Z a k))) -
        ∑ a ∈ C.offers e, physicalTripleConnected S g hw e a t) *
        (Real.exp (2*U) / (D * m e t))) U := by
  dsimp only
  let C := physicalCatalog g S hw
  let t := thinTime D U
  let m (f : CutEdge g) := C.survive hit f
  let z (f : CutEdge g) (x : ℝ) := rawResourceMarginal S g f.val x / m f x - 1
  let Z (a : CutFace S) (f : CutEdge g) :=
    rawResourceMarginal (S.erase a.val) g f.val t / C.omit hit f a t - 1
  have hODE := (true_private_marginal_difference_hasDerivAt S g hg hw hit hh hp e
    (thinTime_inside hD hU) (hnz e)).comp U (thinTime_hasDerivAt hD.ne' U)
  refine hODE.congr_deriv ?_
  have hOne (a : CutFace S) :
      (physicalOmittedTriple S g hw e a t - (1+z e t) * privateOmittedTriple C hit e a t) =
        privateOmittedTriple C hit e a t *
          (z (C.left e a) t + z (C.right e a) t + (Z a e-z e t) +
            (Z a (C.left e a)-z (C.left e a) t) + (Z a (C.right e a)-z (C.right e a) t) +
            distinctThreeNonlinear (Z a e) (Z a (C.left e a)) (Z a (C.right e a))) := by
    rw [← triple_diagonal_cancellation]
    have hL (f : CutEdge g) :
        C.omit hit f a t * (1+Z a f) = rawResourceMarginal (S.erase a.val) g f.val t := by
      rw [show 1+Z a f = rawResourceMarginal (S.erase a.val) g f.val t / C.omit hit f a t
        from by unfold Z; ring,← mul_div_assoc]
      exact mul_div_cancel_left₀ _ (hm a f)
    have hP :
        privateOmittedTriple C hit e a t *
          ((1+Z a e) * ((1+Z a (C.left e a)) * (1+Z a (C.right e a)))) =
          physicalOmittedTriple S g hw e a t := by
      unfold privateOmittedTriple physicalOmittedTriple
      dsimp only
      change (_ * (_ * _)) * (_ * (_ * _)) =
        rawResourceMarginal (S.erase a.val) g e.val t *
          (rawResourceMarginal (S.erase a.val) g (C.left e a).val t *
           rawResourceMarginal (S.erase a.val) g (C.right e a).val t)
      rw [← hL e,← hL (C.left e a),← hL (C.right e a)]
      ring
    rw [mul_sub,hP,mul_comm (privateOmittedTriple C hit e a t) (1+z e t)]
  have hAS : (∑ a ∈ C.offers e, (physicalOmittedTriple S g hw e a t -
      (rawResourceMarginal S g e.val t / m e t) * privateOmittedTriple C hit e a t)) =
      ∑ a ∈ C.offers e, privateOmittedTriple C hit e a t *
        (z (C.left e a) t + z (C.right e a) t + (Z a e-z e t) +
          (Z a (C.left e a)-z (C.left e a) t) + (Z a (C.right e a)-z (C.right e a) t) +
          distinctThreeNonlinear (Z a e) (Z a (C.left e a)) (Z a (C.right e a))) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [← hOne]
    rw [show (1+z e t) = rawResourceMarginal S g e.val t / m e t from by unfold z; ring]
  change ((-(∑ a ∈ C.offers e, (physicalOmittedTriple S g hw e a t -
      (rawResourceMarginal S g e.val t / m e t) * privateOmittedTriple C hit e a t)) -
      ∑ a ∈ C.offers e, physicalTripleConnected S g hw e a t) / m e t) *
        (Real.exp (2*U) / D) = _
  rw [hAS]
  ring

end
end JSP960.TrueFourCycle

