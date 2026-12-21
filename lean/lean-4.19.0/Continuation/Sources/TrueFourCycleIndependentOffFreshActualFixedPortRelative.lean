module

public import TrueFourCycleIndependentOffFreshPhysicalArmRosterCard
public import TrueFourCycleIndependentOffFreshLiteralFixedCellCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Matrix
noncomputable section

def offFreshPhysicalTapeArms (G : Graph) (u : GraphVertex G)
    (m l : ℕ) (x : effectivePhysicalSpoke G u)
    (w : OffFreshWalkCode (effectivePhysicalSpoke G u) m) : List ℕ×List ℕ :=
  let p := offFreshTapeOrderedArms x l (offFreshTapeReached m w)
  (p.1.map (fun e=>offEndpoint u.1 e.1.1),p.2.map (fun e=>offEndpoint u.1 e.1.1))

/-- The host-count input to the signed family is now on the
literal native fixed-port cell. Uniform relative endpoint counts
and per-path counts of allowed true gate tips compose with the
native roundtrip, without paying another factor of the link size. -/
theorem off_fresh_actual_fixed_port_cell_relative
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ→τ∈T)
    (u : GraphVertex G) (hSort : ∀ e∈G.toFinset,e.1<e.2)
    (m l n cap left right k : ℕ) (hl : l ≤ m)
    (x y : effectivePhysicalSpoke G u) (F : Finset (effectivePhysicalSpoke G u))
    (e : Edge) (P Q : DegreeGateWord) (base : Offer)
    (tips : List ℕ×List ℕ→Finset Offer)
    (h d δ : ℝ) (hh : 0<h) (hd : 0<d) (hδ : 0≤δ) (hδ1 : δ≤1/2) :
    let a := u.1
    let X := offEndpoint a x.1.1
    let Y := offEndpoint a y.1.1
    let D := (Fintype.card (effectivePhysicalSpoke G u):ℝ)
    let walks := offFreshSimpleEndpointRoster (offFreshSpokePhysicalLink G u) m x y F
    let paths := walks.image (offFreshPhysicalTapeArms G u m l x)
    let cell := offFreshFixedNativePortCell n cap left right k G e P Q a X Y paths tips
    |D-d|≤δ*d →
    |(walks.card:ℝ)-h^m/D|≤δ*(h^m/D) →
    (∀ w∈paths,|((tips w).card:ℝ)-h|≤δ*h) →
    (∀ w∈paths,
      offFreshReverseLegal G a (offFreshTotalFace a base) X (degreeGateWordLast none P) w.1 ∧
      offFreshReverseLegal G a (offFreshTotalFace a base) Y (degreeGateWordLast none Q) w.2) →
    (∀ w∈paths,∀ τ∈tips w,
      offFreshNativePathTipEncode e P Q a X Y base w.1 w.2 τ∈offFreshNativeMarkedSector n cap left right k G) →
    (∀ z∈cell,
      let w := offFreshDecodePortPaths a X Y P Q z
      z.2.1.1.drop P.length=offFreshReverseWord a (offFreshTotalFace a base) X w.1 ∧
      z.2.1.2.drop Q.length=offFreshReverseWord a (offFreshTotalFace a base) Y w.2) →
    |(cell.card:ℝ)-(h/d)*h^m|≤7*δ*((h/d)*h^m) := by
  intro a X Y D walks paths cell hDegree hWalks hTips hLegal hAdmit hExhaust
  have hD : 0<D := by
    have hx : 0<Fintype.card (effectivePhysicalSpoke G u) := Fintype.card_pos_iff.mpr ⟨x⟩
    change (0:ℝ)<(Fintype.card (effectivePhysicalSpoke G u):ℝ)
    exact_mod_cast hx
  have hEq : (cell.card:ℝ)=∑ w∈paths,((tips w).card:ℝ) :=
    off_fresh_fixed_native_port_cell_card G T complete n cap left right k e P Q a X Y base paths tips
      hLegal hAdmit hExhaust
  have hPathEq : paths.card=walks.card := off_fresh_physical_ordered_arm_roster_card G u hSort m l hl x y F
  have hPaths : |(paths.card:ℝ)-h^m/D|≤δ*(h^m/D) := by rw [hPathEq]; exact hWalks
  rw [hEq]
  exact off_fresh_long_path_tip_relative paths (fun w=>(tips w).card)
    m h d D δ hh hd hD hδ hδ1 hDegree hPaths hTips

#print axioms off_fresh_actual_fixed_port_cell_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
