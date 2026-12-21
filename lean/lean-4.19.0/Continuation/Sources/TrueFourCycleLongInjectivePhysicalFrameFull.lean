module

public import TrueFourCycleLongInjectivePhysicalFrameCount
public import TrueFourCycleLongInjectivePhysicalEndpointInverse
public import TrueFourCycleLongInjectiveSeamInverse
public import TrueFourCycleLongInjectiveEndpointCleanLower
public import Mathlib.Data.List.FinRange
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- All positive, internally simple, old-free physical entries really
are original compatible fork cells, not merely a counting majorant.
The given endpoints may coincide, but no interior label is old. -/
theorem longInjective_positive_clean_word_to_native
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F : LongInjectiveFixedFrame N k G e D) (d a b : ℕ) (h : ℝ) (hh : 0<h)
    (hLong : 2≤a+b) (hD₁ : a+1<d) (hD₂ : b+1<d)
    (hS : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<N)
    (u : GraphVertex G) (hu : u.val=F.anchor)
    (x z : LongInjectiveNeighbour G u) (hx : x.val=F.leftStart) (hz : z.val=F.rightStart)
    (v : Fin (a+b)→effectivePhysicalSpoke G u)
    (hI : Function.Injective v)
    (hOld : ∀ i,offEndpoint u.val (v i).val.val∉F.old)
    (hPos : 0<longInjectiveEndpointWord (effectivePhysicalLink G u h) (a+b)
      (longInjective_neighbour_spoke G u hS x) (longInjective_neighbour_spoke G u hS z) v) :
    ∃ P : List ℕ×List ℕ, F.Paths a b P ∧
      (P.1++P.2.reverse)=List.ofFn (fun i=>offEndpoint u.val (v i).val.val) ∧
      ∃ w : F.Native d a b,longInjectiveLocalDecodes a b w.2.val.val.1.val.val (F.geom P) := by
  let E := longInjective_neighbour_spoke G u hS
  let f (i : Fin (a+b)) := E.symm (v i)
  let W := List.ofFn (fun i=>(f i).val)
  have hEq : (fun i=>E (f i))=v := funext fun i=>E.apply_symm_apply (v i)
  have hLen : W.length=a+b := by simp [W]
  have hNodup : W.Nodup := List.nodup_ofFn.mpr (fun i j H=>
    hI (E.symm.injective (Subtype.ext H : E.symm (v i)=E.symm (v j))))
  have hOldW : ∀ s∈W,s∉F.old := by
    intro s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact hOld i
  have hElig : ∀ s∈F.leftStart::(W++[F.rightStart]),
      s<N ∧ s≠F.anchor ∧ edge F.anchor s∈G := by
    have H (p : LongInjectiveNeighbour G u) :
        p.val<N ∧ p.val≠F.anchor ∧ edge F.anchor p.val∈G := by
      have hh₀ := hN _ (List.mem_toFinset.mpr p.property.2)
      have hv : p.val<N := by
        rcases le_total u.val p.val with hl|hl
        · rwa [edge_of_le hl] at hh₀
        · rw [edge_comm u.val p.val,edge_of_le hl] at hh₀
          exact hl.trans_lt hh₀
      exact ⟨hv,hu ▸ p.property.1,hu ▸ p.property.2⟩
    intro s hs
    simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hs
    rcases hs with hs|hs|hs
    · rw [hs,←hx]
      exact H x
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
      exact H (f i)
    · rw [hs,←hz]
      exact H z
  have hWalk := longInjective_physical_endpoint_positive_to_walk G u hS h hh (a+b) x z f
    (hEq.symm ▸ hPos)
  rw [longInjective_ofFn_snoc,hx,hz] at hWalk
  obtain ⟨hPath,hWhole⟩ := longInjective_fixed_frame_from_seam_word F a b W hLen hS
    hNodup hOldW hElig hWalk
  let P : List ℕ×List ℕ := (W.take a,(W.drop a).reverse)
  have hInterior : P.1++P.2.reverse=W := by simp [P,List.take_append_drop]
  exact ⟨P,hPath,hInterior,longInjective_fixed_frame_path_to_native F d a b
    hLong hD₁ hD₂ P hPath⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
