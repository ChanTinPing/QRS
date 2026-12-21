module

public import RemovalTerminalLawEarlyTrackingBFLRoleHostDrift
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

/-- For an inherited role, direct subtraction on the same pinned fibres
is even simpler than comparing empirical means. Compatible deterministic
scales imply a quadratic error, whether or not the base roster is nonempty. -/
theorem bflRole_direct_fibre_ledger {ι : Type*}
    (P : Finset ι) (X Y Z : ι→ℝ) (κ q a r δ ε : ℝ)
    (hx : ∀ f∈P,|X f-κ|≤r)
    (hy : ∀ f∈P,|Y f-q*a|≤δ)
    (hz : ∀ f∈P,|Z f-a|≤ε) :
    |((∑ f∈P,X f*Y f)-q*(∑ f∈P,X f*Z f))-
        κ*((∑ f∈P,Y f)-q*(∑ f∈P,Z f))|≤(P.card:ℝ)*r*(δ+|q| *ε) := by
  have hpoint (f : ι) (hf : f∈P) : |(X f-κ)*(Y f-q*Z f)|≤r*(δ+|q| *ε) := by
    have hA : |Y f-q*Z f|≤δ+|q| *ε := by
      rw [show Y f-q*Z f=(Y f-q*a)-q*(Z f-a) by ring]
      exact (abs_sub _ _).trans (by
        rw [abs_mul]
        exact add_le_add (hy f hf) (mul_le_mul_of_nonneg_left (hz f hf) (abs_nonneg q)))
    rw [abs_mul]
    exact mul_le_mul (hx f hf) hA (abs_nonneg _) ((abs_nonneg _).trans (hx f hf))
  have hEq :
      ((∑ f∈P,X f*Y f)-q*(∑ f∈P,X f*Z f))-
        κ*((∑ f∈P,Y f)-q*(∑ f∈P,Z f)) =
      ∑ f∈P,(X f-κ)*(Y f-q*Z f) := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    ring
  rw [hEq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpoint).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc]

set_option maxHeartbeats 1400000 in
theorem bflRole_chronological_direct
    (s t u : LadderState) (hs : LadderGood s) (ht : LadderGood t) (hu : LadderGood u)
    (hst : s.last≤t.last) (hsu : s.last≤u.last) (hEt : s.edges⊆t.edges) (hEu : s.edges⊆u.edges)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph) (ed : Edge)
    (he : ed∈s.edges) (κ y r δ ε q : ℝ)
    (hx : ∀ e∈g, |((trackingWedges T g e).card:ℝ)-κ|≤r)
    (hy : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s t ht hst N a b g f-q*y|≤δ)
    (hz : ∀ f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g,
      |bflPrefixFiberCount s u hu hsu N a b g f-y|≤ε) :
    let B := (bflRootedCopies s hs.1 N a b g:ℝ)
    let X := (bflRootedCopies t ht.1 N a b g:ℝ)-q*(bflRootedCopies u hu.1 N a b g:ℝ)
    |(bflRoleNumerator t ht.1 N a b T g ed-q*bflRoleNumerator u hu.1 N a b T g ed)-κ*X|
      ≤ B*r*(δ+|q| *ε) := by
  classical
  let P := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g
  let R (f : Fin (s.last+1)→Fin N) :=
    ((trackingWedges T g (canonicalEdge (bflVertex s f ed.1) (bflVertex s f ed.2))).card:ℝ)
  let Y := bflPrefixFiberCount s t ht hst N a b g
  let Z := bflPrefixFiberCount s u hu hsu N a b g
  have hR : ∀ f∈P, |R f-κ|≤r := fun f hf =>
    hx _ (((bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf).2.2.2 ed he)
  have h := bflRole_direct_fibre_ledger P R Y Z κ q y r δ ε hR hy hz
  have hY := bflRole_prefix_fiber_exact s t hs ht hst hEt N a b T g ed he
  have hZ := bflRole_prefix_fiber_exact s u hs hu hsu hEu N a b T g ed he
  dsimp only at hY hZ
  change bflRoleNumerator t ht.1 N a b T g ed = (∑ f∈P,R f*Y f) at hY
  change bflRoleNumerator u hu.1 N a b T g ed = (∑ f∈P,R f*Z f) at hZ
  have htS : (∑ f∈P,Y f)=(bflRootedCopies t ht.1 N a b g:ℝ) := bflPrefixFiber_sum s t hs ht hst hEt N a b g
  have huS : (∑ f∈P,Z f)=(bflRootedCopies u hu.1 N a b g:ℝ) := bflPrefixFiber_sum s u hs hu hsu hEu N a b g
  rw [←hY,←hZ,htS,huS] at h
  exact h

end JSP960.RemovalTerminalLaw
