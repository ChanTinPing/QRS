module

public import TrueFourCycleIndependentOffFreshFixedNativePortCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Cardinality of the literal native cell under the two geometric
roundtrip directions. This makes it possible to apply the relative
endpoint and tip counts once without an additional branch-size
loss. -/
theorem off_fresh_fixed_native_port_cell_card
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (N d l r k : ℕ) (e : Edge) (P Q : DegreeGateWord) (a x y : ℕ) (base : Offer)
    (paths : Finset (List ℕ×List ℕ)) (tips : List ℕ×List ℕ→Finset Offer)
    (hLegal : ∀ z∈paths,
      offFreshReverseLegal G a (offFreshTotalFace a base) x (degreeGateWordLast none P) z.1 ∧
      offFreshReverseLegal G a (offFreshTotalFace a base) y (degreeGateWordLast none Q) z.2)
    (hAdmit : ∀ z∈paths,∀ τ∈tips z,
      offFreshNativePathTipEncode e P Q a x y base z.1 z.2 τ∈offFreshNativeMarkedSector N d l r k G) :
    let cell := offFreshFixedNativePortCell N d l r k G e P Q a x y paths tips
    (∀ z∈cell,
      let w := offFreshDecodePortPaths a x y P Q z
      z.2.1.1.drop P.length=offFreshReverseWord a (offFreshTotalFace a base) x w.1 ∧
      z.2.1.2.drop Q.length=offFreshReverseWord a (offFreshTotalFace a base) y w.2) →
    (cell.card:ℝ)=∑ p∈paths,((tips p).card:ℝ) := by
  intro cell hExhaust
  let enc (z : OffFreshPathTip (List ℕ×List ℕ) Offer paths tips) :=
    offFreshNativePathTipEncode e P Q a x y base z.1.val.1 z.1.val.2 z.2.val
  have hImage : cell=Finset.univ.image enc :=
    off_fresh_fixed_native_port_cell_image G T complete N d l r k e P Q a x y base paths tips
      hLegal hAdmit hExhaust
  have hInj : Function.Injective enc := by
    rintro ⟨p,τ⟩ ⟨r,σ⟩ h
    obtain ⟨hL,hR,hMark⟩ := off_fresh_native_path_tip_encode_inj G T complete e P Q a x y base
      p.1.1 p.1.2 r.1.1 r.1.2 τ.1 σ.1
      (hLegal p.1 p.2).1 (hLegal p.1 p.2).2 (hLegal r.1 r.2).1 (hLegal r.1 r.2).2 h
    have hEq : p=r := Subtype.ext (Prod.ext hL hR)
    subst r
    have hEqMark : τ=σ := Subtype.ext hMark
    subst σ
    rfl
  rw [hImage]
  exact (off_fresh_admitted_path_tip_image_card N d l r k G paths tips enc hInj
    (fun z=>hAdmit z.1.val z.1.property z.2.val z.2.property)).2

#print axioms off_fresh_fixed_native_port_cell_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
