module

public import TrueFourCycleNormalizedGate
public import BookPrivateCavityHost
@[expose] public section

/-! The exact genuine minus private marginal drift on the same
physical host. Only nonzero private survival is required to divide. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity Filter Set
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def privateOmittedTriple {E V : Type*} [DecidableEq V] (C : Catalog (E := E) (T := V))
    (hit : E → V → ℝ → ℝ) (e : E) (a : V) (t : ℝ) : ℝ :=
  C.omit hit e a t * (C.omit hit (C.left e a) a t * C.omit hit (C.right e a) a t)

theorem private_survive_hasDerivAt {E V : Type*} [DecidableEq V]
    (C : Catalog (E := E) (T := V)) (hit : E → V → ℝ → ℝ)
    (hh : ∀ e a, Continuous (hit e a)) (hp : C.pairedOnUnit hit) (e : E)
    {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (C.survive hit e) (-∑ a ∈ C.offers e, privateOmittedTriple C hit e a t) t := by
  have H (a : V) (_ : a ∈ C.offers e) :
      HasDerivAt (fun x => 1 - hit e a x)
        (-(C.omit hit (C.left e a) a t * C.omit hit (C.right e a) a t)) t := by
    change HasDerivAt ((fun _ : ℝ => 1) - hit e a) _ t
    simpa only [zero_sub] using
      (hasDerivAt_const t (1:ℝ)).sub
        (paired_hit_hasDerivAt_local C hit hh e a t (pairedOnUnit.eventually_eq hp e a ht))
  change HasDerivAt (fun x => ∏ a ∈ C.offers e, (1 - hit e a x)) _ t
  have hd := HasDerivAt.fun_finsetProd H
  convert hd using 1
  simp only [Catalog.omit, privateOmittedTriple, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]

def physicalOmittedTriple (S : Finset Offer) (g : Graph) (hw : ∀ a ∈ S, Eligible g a)
    (e : CutEdge g) (a : CutFace S) (t : ℝ) : ℝ :=
  let C := physicalCatalog g S hw
  let L (f : CutEdge g) := rawResourceMarginal (S.erase a.val) g f.val t
  L e * (L (C.left e a) * L (C.right e a))

def physicalTripleConnected (S : Finset Offer) (g : Graph) (hw : ∀ a ∈ S, Eligible g a)
    (e : CutEdge g) (a : CutFace S) (t : ℝ) : ℝ :=
  gateEligibilityMean (S.erase a.val) g a.val t - physicalOmittedTriple S g hw e a t

theorem physicalMarginalForcing_eq_sum_catalog (S : Finset Offer) (g : Graph)
    (hw : ∀ a ∈ S, Eligible g a) (e : CutEdge g) (t : ℝ) :
    physicalMarginalForcing S g e.val t =
      ∑ a ∈ (physicalCatalog g S hw).offers e, gateEligibilityMean (S.erase a.val) g a.val t := by
  classical
  unfold physicalMarginalForcing
  rw [Finset.sum_filter]
  rw [← Finset.sum_attach]
  unfold physicalCatalog cutCatalog
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  have h : e ∈ physicalFace g S hw a ↔ e.val ∈ a.val.edges :=
    (mem_physicalFace g S hw a e).trans mem_faceEdges
  by_cases hs : e.val ∈ a.val.edges <;> simp [h,hs]

/-- Physical time derivative (the exact drift before deterministic
log-time change). It keeps both terms, including the signed connected
triangle forcing; it does not estimate either. -/
theorem true_private_marginal_difference_hasDerivAt
    (S : Finset Offer) (g : Graph) (hg : g.Nodup) (hw : ∀ a ∈ S, Eligible g a)
    (hit : CutEdge g → CutFace S → ℝ → ℝ) (hh : ∀ e a, Continuous (hit e a))
    (hp : (physicalCatalog g S hw).pairedOnUnit hit) (e : CutEdge g)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hnz : (physicalCatalog g S hw).survive hit e t ≠ 0) :
    let C := physicalCatalog g S hw
    let m := C.survive hit e
    let r := rawResourceMarginal S g e.val
    HasDerivAt (fun u => r u / m u - 1)
      ((-(∑ a ∈ C.offers e, (physicalOmittedTriple S g hw e a t -
        (r t / m t) * privateOmittedTriple C hit e a t)) -
        ∑ a ∈ C.offers e, physicalTripleConnected S g hw e a t) / m t) t := by
  dsimp only
  let C := physicalCatalog g S hw
  let m := C.survive hit e
  let r := rawResourceMarginal S g e.val
  let H (a : CutFace S) := gateEligibilityMean (S.erase a.val) g a.val t
  have hdR : HasDerivAt r (-∑ a ∈ C.offers e, H a) t := by
    rw [← physicalMarginalForcing_eq_sum_catalog S g hw e t]
    exact rawResourceMarginal_hasDerivAt S g hg e.val ht.1 ht.2
  have hdM := private_survive_hasDerivAt C hit hh hp e ht
  convert ((hdR.div hdM hnz).sub_const (1:ℝ)) using 1
  simp only [physicalTripleConnected, H, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [C,m,r]
  field_simp [hnz]
  ring

end
end JSP960.TrueFourCycle

