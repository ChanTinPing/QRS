module

public import TrueFourCycleLongInjectivePhysicalEndpoint
public import TrueFourCycleEffectivePhysicalLinkRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_ofFn_snoc {α : Type*} {m : ℕ} (f : Fin m→α) (z : α) :
    List.ofFn (Fin.snoc (α:=fun _=>α) f z)=List.ofFn f++[z] := by
  induction m with
  | zero => rw [List.ofFn_succ]; simp; exact Fin.snoc_last (α:=fun _ : Fin (0+1)=>α) z f
  | succ m hm =>
    have h : Fin.snoc (α:=fun _=>α) f z=Fin.cons (α:=fun _=>α) (f 0) (Fin.snoc (α:=fun _=>α) (Fin.tail f) z) := by
      rw [Fin.cons_snoc_eq_snoc_cons,Fin.cons_self_tail]
    rw [h,List.ofFn_cons,hm,List.ofFn_succ,List.cons_append]
    rfl

theorem longInjective_ofFn_get_cast {α : Type*} (W : List α) (m : ℕ) (h : W.length=m) :
    List.ofFn (fun i : Fin m=>W.get (Fin.cast h.symm i))=W := by
  subst m
  exact List.ofFn_get _

/-- Every retained internally fresh physical path contributes exactly
one normalized matrix monomial. Projection forgets only the
deterministic split and keeps the original destination fixed. -/
theorem longInjective_physical_frame_count
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (a b : ℕ) (h : ℝ) (hh : 0≤h)
    (hS : ∀ e∈G.toFinset,e.1<e.2)
    (u : GraphVertex G) (hu : u.val=F.anchor)
    (x z : LongInjectiveNeighbour G u) (hx : x.val=F.leftStart) (hz : z.val=F.rightStart)
    (S : Finset (List ℕ×List ℕ)) (hPaths : ∀ P∈S,F.Paths a b P) :
    (S.card:ℝ)*(h⁻¹)^(a+b+1) ≤
       ((effectivePhysicalLink G u h)^(a+b+1))
         (longInjective_neighbour_spoke G u hS x)
         (longInjective_neighbour_spoke G u hS z) := by
  let W (P : List ℕ×List ℕ) := P.1++P.2.reverse
  have hLen (P : ↥S) : (W P.val).length=a+b := by
    have H := hPaths P.val P.property
    simp [W,H.1,H.2.1]
  have hRead (P : ↥S) := longInjective_fixed_frame_seam_word F a b P.val (hPaths P.val P.property)
  let L (P : ↥S) (i : Fin (a+b)) : ℕ := (W P.val).get (Fin.cast (hLen P).symm i)
  have hOf (P : ↥S) : List.ofFn (L P)=W P.val := by
    exact longInjective_ofFn_get_cast _ _ (hLen P)
  let f (P : ↥S) (i : Fin (a+b)) : LongInjectiveNeighbour G u := by
    let v := L P i
    have hv : v∈W P.val := List.get_mem _ _
    have hw : v ∈ F.leftStart::longInjectiveSeamVertices F.rightStart P.val :=
      List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hv)))
    have H := (hRead P).2.2.2.2 v hw
    exact ⟨v,hu.symm ▸ H.2.1,hu.symm ▸ H.2.2⟩
  let E := longInjective_neighbour_spoke G u hS
  let q : ↥S ↪ (Fin (a+b) → effectivePhysicalSpoke G u) :=
    ⟨fun P i=>E (f P i),by
      intro P Q hPQ
      have hLabels : L P=L Q := funext fun i=>
        congrArg Subtype.val (E.injective (congrFun hPQ i))
      have hInterior : W P.val=W Q.val := by rw [←hOf P,←hOf Q,hLabels]
      apply Subtype.ext
      apply longInjective_seam_vertices_injective_at F.rightStart a P.val Q.val
        (hPaths _ P.property).1 (hPaths _ Q.property).1
      change W P.val++[F.rightStart]=W Q.val++[F.rightStart]
      rw [hInterior]⟩
  have hQ (P : ↥S) :
      longInjectiveEndpointWord (effectivePhysicalLink G u h) (a+b) (E x) (E z) (q P) =
        (h⁻¹)^(a+b+1) := by
    apply longInjective_physical_endpoint_word_mass G u hS h _ x z (f P)
    rw [longInjective_ofFn_snoc]
    change longInjectiveLinkWalk G x.val (List.ofFn (L P)++[z.val])
    rw [hOf,hx,hz]
    exact (hRead P).1
  have hBound := longInjective_weighted_endpoint_projection (effectivePhysicalLink G u h)
    (effective_physical_link_nonneg G u hh) (a+b) (E x) (E z) q
    (fun _=>(h⁻¹)^(a+b+1)) (fun P=>(hQ P).ge)
  simpa using hBound

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
