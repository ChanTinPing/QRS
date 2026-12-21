module

public import TrueFourCycleIndependentOffShortOrderedEntryCleanBackPort
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def OffShortNativeCompatibleSigma
    (N d a b k : ℕ) (G : Graph) (τ : Offer) (e : CutEdge G) :=
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ b∈T,Eligible G b := fun _ hb=>(mem_filter.mp hb).2
  Σ p : {p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G //
      p.val∈offShortCleanLocalPorts N d a b G ∧ p.val.2.2=τ},
    {D : List (OffNativeTrunkStep G T) //
      D.length=k ∧ offNativeTrunkChain hw (offShortActualLocalPivot N d a b G p.val) D e ∧
      ∀ j,¬offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p.val)
        (D.map OffNativeTrunkStep.move) j}

def offShortNativeCompatibleGraft
    (N d a b k : ℕ) (G : Graph) (τ : Offer) (e : CutEdge G)
    (x : OffShortNativeCompatibleSigma N d a b k G τ e) : DegreeGateHostMarkedObject :=
  let P := (x.2.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
  (e.val,(P++x.1.val.val.2.1.1,P++x.1.val.val.2.1.2),τ)

/-- Fixed physical (root, type, lengths, common depth) finite pair
roster, in both distinct marked orientations. -/
def offShortActualOrderedLengthCell
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  let A := offShortActualOneOrientedCell N d k B L J G base τ e hSort
  (A∪A.map offNativeSwapMarks.toEmbedding).filter (fun z=>
    z.2.1.1.length=k+1+a ∧ z.2.1.2.length=k+1+b)

theorem off_short_native_compatible_graft_injective
    (N d a b k : ℕ) (G : Graph) (τ : Offer) (e : CutEdge G) :
    Function.Injective (offShortNativeCompatibleGraft N d a b k G τ e) := by
  rintro ⟨p,D⟩ ⟨q,E⟩ h
  let P := (D.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
  let Q := (E.val.reverse.map OffNativeTrunkStep.flip).map OffNativeTrunkStep.raw
  have hL : P++p.val.val.2.1.1=Q++q.val.val.2.1.1 :=
    congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.1) h
  have hR : P++p.val.val.2.1.2=Q++q.val.val.2.1.2 :=
    congrArg (fun x : DegreeGateHostMarkedObject=>x.2.1.2) h
  have hPL : P.length=k := by simp [P,D.property.1]
  have hQL : Q.length=k := by simp [Q,E.property.1]
  have hPQ : P=Q := by
    have h := congrArg (List.take k) hL
    rw [←hPL, List.take_left, hPL, ←hQL, List.take_left] at h
    exact h
  have hW : p.val.val.2.1.1=q.val.val.2.1.1 := List.append_cancel_left (hPQ ▸ hL)
  have hV : p.val.val.2.1.2=q.val.val.2.1.2 := List.append_cancel_left (hPQ ▸ hR)
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ t∈T,Eligible G t := fun _ h=>(mem_filter.mp h).2
  have hD := off_native_trunk_chain_reverse hw D.val _ e D.property.2.1
  have hE := off_native_trunk_chain_reverse hw E.val _ e E.property.2.1
  have hf := off_native_decorated_raw_end hw _ e _ hD
  have hg := off_native_decorated_raw_end hw _ e _ hE
  have hPort : p=q := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact hf.symm.trans ((congrArg (degreeGateWordEnd e.val) hPQ).trans hg)
    · exact Prod.ext (Prod.ext hW hV) (p.property.2.trans q.property.2.symm)
  subst q
  have hRev := off_native_decorated_raw_injective hw _ _ e _ _ hD hE hPQ
  have hBack := congrArg (fun X : List (OffNativeTrunkStep G T)=>
    X.reverse.map OffNativeTrunkStep.flip) hRev
  have hDE : D=E := Subtype.ext (by simpa only [off_native_trunk_reverse_involution] using hBack)
  subst E
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
