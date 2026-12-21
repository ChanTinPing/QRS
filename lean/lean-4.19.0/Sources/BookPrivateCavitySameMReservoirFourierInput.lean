module

public import BookPrivateCavitySameMReservoirPhysicalChecks
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
open Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

structure PhysicalFourierInput (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (q ε : ℝ) (k : ℕ) (b : Sym2 V→Bool) : Prop where
  endpoints : ∀ e∈physicalReservoir A sym b,physicalU e≠physicalV e
  cross : ∀ S : Finset V, q*Fintype.card V/20*((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤
      ((crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ)
  noncross : ∀ S : Finset V, q^2*(Fintype.card V:ℝ)^2/160 ≤
      (((physicalReservoir A sym b)\crossingSet (physicalReservoir A sym b) physicalU physicalV S).card:ℝ)
  adm : Admissible (3*k) (physicalReservoir A sym b)
    (reservoirTriangles physicalTriangleSites (fullExposedEdges A sym b) (physicalReservoir A sym b))
    (privateEdges (fullExposedEdges A sym b))
  feasible : ∀ e∈physicalReservoir A sym b,
    Compatible (reservoirTriangles physicalTriangleSites (fullExposedEdges A sym b) (physicalReservoir A sym b))
      (privateEdges (fullExposedEdges A sym b)) {e}
  mass_lo : q*(Fintype.card V:ℝ)^2/60≤(physicalReservoir A sym b).card
  mass_hi : ((physicalReservoir A sym b).card:ℝ)≤(1+ε)*q*(Fintype.card V:ℝ)^2
  residual : reservoirResidual A sym b≤(physicalReservoir A sym b).card
  residual_lo : (1-ε)*q*(allFullHost A sym).card≤reservoirResidual A sym b
  residual_hi : ((reservoirResidual A sym b):ℝ)≤(1+ε)*q*(allFullHost A sym).card

theorem physical_checks_to_fourier (A : V→V→Bool) (sym : ∀x y,A x y=A y x)
    (q ε : ℝ) (k : ℕ) (b : Sym2 V→Bool) (hq : 0≤q) (hε : 0≤ε) (hV : 3≤Fintype.card V)
    (hTri : ∀ x y z, A x y=true → A x z=true → A y z=true → False)
    (h : PhysicalMaskChecks A sym q ε k b) : PhysicalFourierInput A sym q ε k b := by
  have hx := physical_crossing_guard A sym b q hq hTri h.cuts
  obtain ⟨hA,hF⟩ := physical_admissible_of_good_pivots A sym b k h.pivots hTri
  refine ⟨?_,hx,physical_noncrossing_guard A sym b q hTri h.noncross,hA,hF,
    physical_reservoir_mass_lower _ q hq hV hx,physical_reservoir_mass_upper A sym b q ε hq hε ?_,
    physical_residual_le A sym b hTri,?_,?_⟩
  · intro e he hEq
    have hs := physicalEndpoints_spec e
    have hd : e.IsDiag := by rw [←hs]; exact Sym2.mk_isDiag_iff.mpr hEq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1 hd
  · have hm := h.markCount
    simpa only [mul_assoc] using hm
  · have hL := (abs_le.mp h.hostCount).1
    nlinarith
  · have hU := (abs_le.mp h.hostCount).2
    nlinarith

omit [Fintype (Sym2 V)] in
theorem physical_max_cut_exists (L : Finset (Sym2 V)) :
    ∃ S₀ : Finset V, ∀ S : Finset V,
      (crossingSet L physicalU physicalV S).card≤(crossingSet L physicalU physicalV S₀).card := by
  obtain ⟨S₀,_,hS₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (fun S => (crossingSet L physicalU physicalV S).card) ⟨∅,Finset.mem_univ _⟩
  exact ⟨S₀,fun S => hS₀ S (Finset.mem_univ _)⟩

end JSP960.BookPrivateCavity.SameM.Reservoir

