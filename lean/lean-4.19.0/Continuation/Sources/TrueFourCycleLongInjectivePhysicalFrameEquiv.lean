module

public import TrueFourCycleLongInjectivePhysicalFrameFull
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def LongInjectiveCleanWord {G : Graph} (u : GraphVertex G) (h : ℝ)
    (m : ℕ) (Old : Finset ℕ) (x z : effectivePhysicalSpoke G u) :=
  {v : Fin m→effectivePhysicalSpoke G u // Function.Injective v ∧
    (∀ i,offEndpoint u.val (v i).val.val∉Old) ∧
    0<longInjectiveEndpointWord (effectivePhysicalLink G u h) m x z v}

theorem longInjective_clean_word_labels_inj {G : Graph} (u : GraphVertex G)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (m : ℕ) :
    Function.Injective (fun v : Fin m→effectivePhysicalSpoke G u=>
      List.ofFn (fun i=>offEndpoint u.val (v i).val.val)) := by
  let E := longInjective_neighbour_spoke G u hS
  intro v w h
  funext i
  apply E.symm.injective
  apply Subtype.ext
  exact congrFun (List.ofFn_injective h) i

theorem longInjective_path_exists_clean_word
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (a b : ℕ) (h : ℝ) (hh : 0<h)
    (hS : ∀ e∈G.toFinset,e.1<e.2)
    (u : GraphVertex G) (hu : u.val=F.anchor) (x z : LongInjectiveNeighbour G u)
    (hx : x.val=F.leftStart) (hz : z.val=F.rightStart)
    (P : List ℕ×List ℕ) (hP : F.Paths a b P) :
    ∃ v : LongInjectiveCleanWord u h (a+b) F.old
        (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z),
      List.ofFn (fun i=>offEndpoint u.val (v.val i).val.val)=P.1++P.2.reverse := by
  let W := P.1++P.2.reverse
  have hW := longInjective_fixed_frame_seam_word F a b P hP
  have hLen : W.length=a+b := by simp [W,hP.1,hP.2.1]
  let l (i : Fin (a+b)) := W.get (Fin.cast hLen.symm i)
  have hOf : List.ofFn l=W := longInjective_ofFn_get_cast W _ hLen
  let f (i : Fin (a+b)) : LongInjectiveNeighbour G u := by
    have hm : l i∈W := List.get_mem _ _
    have hw : l i∈F.leftStart::longInjectiveSeamVertices F.rightStart P :=
      List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hm)))
    have H := hW.2.2.2.2 _ hw
    exact ⟨l i,hu.symm ▸ H.2.1,hu.symm ▸ H.2.2⟩
  let E := longInjective_neighbour_spoke G u hS
  let v := fun i=>E (f i)
  have hLabel (i : Fin (a+b)) : offEndpoint u.val (v i).val.val=l i :=
    offEndpoint_of_spoke u.val (l i) (f i).property.1.symm
  have hlInj : Function.Injective l := List.nodup_ofFn.mp (hOf.symm ▸ hW.2.2.1)
  have hI : Function.Injective v := fun i j H=>hlInj (congrArg Subtype.val (E.injective H))
  have hOld (i : Fin (a+b)) : offEndpoint u.val (v i).val.val∉F.old := by
    rw [hLabel]
    exact hW.2.2.2.1 (l i) (List.get_mem _ _)
  have hp : longInjectiveEndpointWord (effectivePhysicalLink G u h) (a+b) (E x) (E z) v =
      (h⁻¹)^(a+b+1) := by
    apply longInjective_physical_endpoint_word_mass G u hS h _ x z f
    rw [longInjective_ofFn_snoc]
    change longInjectiveLinkWalk G x.val (List.ofFn l++[z.val])
    rw [hOf,hx,hz]
    exact hW.1
  refine ⟨⟨v,hI,hOld,by rw [hp]; positivity⟩,?_⟩
  simpa only [hLabel] using hOf

/-- Exact finite geometry. Positive clean matrix words and the
literal original compatible sigma at this fixed frame are the same
finite set, with ordered arms and original mark type unchanged. -/
def longInjective_native_clean_matrix_equiv
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ) (h : ℝ) (hh : 0<h)
    (hLong : 2≤a+b) (hD₁ : a+1<d) (hD₂ : b+1<d)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<N)
    (u : GraphVertex G) (hu : u.val=F.anchor) (x z : LongInjectiveNeighbour G u)
    (hx : x.val=F.leftStart) (hz : z.val=F.rightStart) :
    F.Native d a b ≃ LongInjectiveCleanWord u h (a+b) F.old
      (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z) := by
  let Q := LongInjectiveCleanWord u h (a+b) F.old
    (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z)
  let P := {p : List ℕ×List ℕ // F.Paths a b p}
  let label (v : Q) := List.ofFn (fun i=>offEndpoint u.val (v.val i).val.val)
  let enc (w : P) : Q := Classical.choose
    (longInjective_path_exists_clean_word F a b h hh hS u hu x z hx hz w.val w.property)
  have hEnc (w : P) : label (enc w)=w.val.1++w.val.2.reverse := Classical.choose_spec
    (longInjective_path_exists_clean_word F a b h hh hS u hu x z hx hz w.val w.property)
  have hBij : Function.Bijective enc := by
    constructor
    · intro a' b' h
      have H := (hEnc a').symm.trans ((congrArg label h).trans (hEnc b'))
      apply Subtype.ext
      apply longInjective_seam_vertices_injective_at F.rightStart a a'.val b'.val a'.property.1 b'.property.1
      exact congrArg (fun L=>L++[F.rightStart]) H
    · intro v
      obtain ⟨w,hw,hW,_⟩ := longInjective_positive_clean_word_to_native F d a b h hh hLong
        hD₁ hD₂ hS hN u hu x z hx hz v.val v.property.1 v.property.2.1 v.property.2.2
      let ww : P := ⟨w,hw⟩
      refine ⟨ww,Subtype.ext ?_⟩
      exact longInjective_clean_word_labels_inj u hS (a+b) ((hEnc ww).trans hW)
  exact (longInjective_fixed_frame_equiv F d a b hLong hD₁ hD₂).symm.trans
    (Equiv.ofBijective enc hBij)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
