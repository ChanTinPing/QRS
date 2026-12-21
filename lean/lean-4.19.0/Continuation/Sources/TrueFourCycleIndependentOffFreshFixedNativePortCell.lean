module

public import TrueFourCycleIndependentOffFreshConcreteCellEncode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def offFreshDecodePortPaths (a x y : ℕ) (P Q : DegreeGateWord)
    (z : DegreeGateHostMarkedObject) : List ℕ×List ℕ :=
  ((degreeGateOrientedWords (a,x) (z.2.1.1.drop P.length)).map Prod.fst,
   (degreeGateOrientedWords (a,y) (z.2.1.2.drop Q.length)).map Prod.fst)

theorem off_fresh_decode_encode_port_paths
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (e : Edge) (P Q : DegreeGateWord) (a x y : ℕ) (base τ : Offer) (L R : List ℕ)
    (hL : offFreshReverseLegal G a (offFreshTotalFace a base) x (degreeGateWordLast none P) L)
    (hR : offFreshReverseLegal G a (offFreshTotalFace a base) y (degreeGateWordLast none Q) R) :
    offFreshDecodePortPaths a x y P Q (offFreshNativePathTipEncode e P Q a x y base L R τ)=(L,R) := by
  have hVL := (off_fresh_reverse_actual_arm G T complete a base x
    (degreeGateWordLast none P) L hL).2
  have hVR := (off_fresh_reverse_actual_arm G T complete a base y
    (degreeGateWordLast none Q) R hR).2
  unfold offFreshDecodePortPaths offFreshNativePathTipEncode
  dsimp only
  rw [List.drop_left,List.drop_left,hVL,hVR]
  simp [List.map_map,Function.comp_def]

/-- Filter the literal marked roster by the fixed physical port and
the typed allowed shape/terminal data. Arm length, path freshness
and both orientations reside in the selected finite path roster. -/
def offFreshFixedNativePortCell
    (N d l r k : ℕ) (G : Graph) (e : Edge) (P Q : DegreeGateWord) (a x y : ℕ)
    (paths : Finset (List ℕ×List ℕ)) (tips : List ℕ×List ℕ→Finset Offer) :
    Finset DegreeGateHostMarkedObject :=
  (offFreshNativeMarkedSector N d l r k G).filter fun z=>
    z.1=e ∧ z.2.1.1.take P.length=P ∧ z.2.1.2.take Q.length=Q ∧
      offFreshDecodePortPaths a x y P Q z∈paths ∧ z.2.2∈tips (offFreshDecodePortPaths a x y P Q z)

/-- Exact coverage of the native fixed-port cell once the physical
eligibility and reconstructed raw suffix are supplied by the
actual chart. Hypotheses concern only the original roster
classifiers; the conclusion does not move a mark to a new slot. -/
theorem off_fresh_fixed_native_port_cell_image
    (G : Graph) (T : Finset Offer) (complete : ∀ τ,Eligible G τ → τ∈T)
    (N d l r k : ℕ) (e : Edge) (P Q : DegreeGateWord) (a x y : ℕ) (base : Offer)
    (paths : Finset (List ℕ×List ℕ)) (tips : List ℕ×List ℕ→Finset Offer)
    (hLegal : ∀ z∈paths,
      offFreshReverseLegal G a (offFreshTotalFace a base) x (degreeGateWordLast none P) z.1 ∧
      offFreshReverseLegal G a (offFreshTotalFace a base) y (degreeGateWordLast none Q) z.2)
    (hAdmit : ∀ z∈paths,∀ τ∈tips z,
      offFreshNativePathTipEncode e P Q a x y base z.1 z.2 τ∈offFreshNativeMarkedSector N d l r k G) :
    let cell := offFreshFixedNativePortCell N d l r k G e P Q a x y paths tips
    let encode (z : OffFreshPathTip (List ℕ×List ℕ) Offer paths tips) :=
      offFreshNativePathTipEncode e P Q a x y base z.1.val.1 z.1.val.2 z.2.val
    (∀ z∈cell,
      let w := offFreshDecodePortPaths a x y P Q z
      z.2.1.1.drop P.length=offFreshReverseWord a (offFreshTotalFace a base) x w.1 ∧
      z.2.1.2.drop Q.length=offFreshReverseWord a (offFreshTotalFace a base) y w.2) →
    cell=Finset.univ.image encode := by
  intro cell encode hExhaust
  apply off_fresh_literal_cell_eq_admitted_path_tip_image cell paths tips encode
  · rintro ⟨⟨⟨L,R⟩,hP⟩,⟨τ,hτ⟩⟩
    obtain ⟨hL,hR⟩ := hLegal (L,R) hP
    have hD := off_fresh_decode_encode_port_paths G T complete e P Q a x y base τ L R hL hR
    apply Finset.mem_filter.mpr
    refine ⟨hAdmit (L,R) hP τ hτ,rfl,?_,?_,?_,?_⟩
    · exact List.take_left
    · exact List.take_left
    · change offFreshDecodePortPaths a x y P Q (offFreshNativePathTipEncode e P Q a x y base L R τ)∈paths
      rw [hD]
      exact hP
    · change τ∈tips (offFreshDecodePortPaths a x y P Q (offFreshNativePathTipEncode e P Q a x y base L R τ))
      rw [hD]
      exact hτ
  · intro z hz
    obtain ⟨hL,hR⟩ := hExhaust z hz
    obtain ⟨_,he,hP,hQ,hShape,hTip⟩ := Finset.mem_filter.mp hz
    let w := offFreshDecodePortPaths a x y P Q z
    refine ⟨⟨⟨w,hShape⟩,⟨z.2.2,hTip⟩⟩,?_⟩
    apply Prod.ext he.symm
    change ((P++offFreshReverseWord a (offFreshTotalFace a base) x w.1,
      Q++offFreshReverseWord a (offFreshTotalFace a base) y w.2),z.2.2)=z.2
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change P++offFreshReverseWord a (offFreshTotalFace a base) x w.1=z.2.1.1
      exact (congrArg₂ List.append hP.symm hL.symm).trans (List.take_append_drop _ _)
    · change Q++offFreshReverseWord a (offFreshTotalFace a base) y w.2=z.2.1.2
      exact (congrArg₂ List.append hQ.symm hR.symm).trans (List.take_append_drop _ _)

#print axioms off_fresh_fixed_native_port_cell_image
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
