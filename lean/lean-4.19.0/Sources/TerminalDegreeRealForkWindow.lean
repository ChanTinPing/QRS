module

public import TerminalDegreeForkLayerCount
public import TerminalDegreeCountedFirstExtraFork
public import TerminalDegreeShortForkWordCount
@[expose] public section

/-! The finite strict scan itself now gives the two witness chart
classes that enter the probability budget. There are no ad hoc
negative constraints or extra forbidden seeds in the counting step. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
open CanonicalDefect Chronological SeedOrigin ActualSpines LongBin
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_live_dag_birth_bounded (n : ℕ) (hg : ∀ e∈g.toFinset,e.1<n ∧ e.2<n)
    (P : List (ℕ×ℕ×ℕ)) (hE : ∀ p∈P,edge p.1 p.2.1∈g.toFinset ∧ edge p.1 p.2.2∈g.toFinset) :
    ∀ v∈P.map Prod.fst,v<n := by
  intro v hv
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hv
  have h := hg _ (hE _ hq).1
  unfold edge at h
  rcases le_total q.1 q.2.1 with he|he
  · simpa [min_eq_left he] using h.1
  · simpa [max_eq_left he] using h.2

theorem degree_actual_fork_has_paid_window
    (hi : ∀ T∈os,Eligible g T) (r : R) (f : Finset (HostEdge g))
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (get : Address R g os L→ℝ)
    (pre post : List (Event (Op R g os L))) (q : Op R g os L)
    (split : DegreeTrace (rootCall r f) fuel t get=pre.map CanonicalDefect.erase ++ Event.enter q.1::post.map CanonicalDefect.erase)
    (hN : (DegreeTrace (rootCall r f) fuel t get).Nodup)
    (G : ExtraAt (spec hi (·=rootCall r f)) pre.reverse q)
    (seed : Finset Edge) (n ell : ℕ) (u x : Fin n) (hUx : u≠x)
    (hSeed : edge u.val x.val∈g.toFinset)
    (hO : Origin seed ({u.val,x.val}:Finset ℕ) G.before.state)
    (hInitial : ∀ v∈({u.val,x.val}:Finset ℕ),v∈G.before.state.known ∧ G.before.state.data.rank v=0)
    (hReg : Regular (physicalCall (rootCall (os:=os) (L:=L) r f)))
    (hFocus : focusInside (rootCall (os:=os) (L:=L) r f) ({u.val,x.val}:Finset ℕ))
    (hg : ∀ e∈g.toFinset,e.1<n ∧ e.2<n) :
    ∃ v : DegreeForkWords os,
      (∀ p : List (OfferType os),p <+: v.1++v.2.1 → p <+: v.1++v.2.2 → p <+: v.1) ∧
      (∀ o∈ancestryAddresses (rootCall r f) (v.1++v.2.1)++ancestryAddresses (rootCall r f) (v.1++v.2.2),
        Event.enter o∈DegreeTrace (rootCall r f) fuel t get) ∧
      pathConditions get fuel (rootCall r f) t (v.1++v.2.1) ∧
      pathConditions get fuel (rootCall r f) t (v.1++v.2.2) ∧
      (0<(degreeForkConcat v).length) ∧
      (∀ m,(degreeForkConcat v).length=m+1→
        DegreeShortForkChart g u x m ((degreeForkConcat v).map Subtype.val)) ∧
      (ell≤(degreeForkConcat v).length →
        DegreeLateForkChart g n ell
          (degreeFixedForkPins (rootCall (L:=L) r f) {u.val,x.val}
            (degreeForkClip ((degreeForkConcat v).length-ell) v))
          (((degreeForkConcat v).drop ((degreeForkConcat v).length-ell)).map Subtype.val)) := by
  classical
  let U : Finset ℕ := {u.val,x.val}
  let c := rootCall (os:=os) (L:=L) r f
  obtain ⟨h,a,b,P,Q,T,born,hMax,hEntered,hBorn,hHp,hQa,hTb,hC1,hC2,hL,hR,hH,hA,hB,hD,hPos,hz,hy,hEx,hDist,hNo⟩:=
    degree_first_extra_actual_counted_fork hi r f fuel hFuel t get pre post q split hN G seed U hO hInitial hReg hFocus
  let v : DegreeForkWords os := (h,a,b)
  let F := P++Q++T
  have hFaces : (degreeForkConcat v).map (faceVerts ∘ Subtype.val)=
      F.map (fun z=>{z.1,z.2.1,z.2.2}) := by
    simp only [degreeForkConcat,v,F,List.map_append,hH,hA,hB]
  have hLen := congrArg List.length hFaces
  simp only [List.length_map] at hLen
  have hFM : G.z∈F.map Prod.fst := by
    rw [List.map_append]
    exact List.mem_append_left _ (List.mem_of_getLast? hz)
  have hPL : 0<(degreeForkConcat v).length := by
    rw [hLen]
    have hP := List.length_pos_of_mem hFM
    simpa using hP
  have hLab := degree_live_dag_birth_bounded n hg F hPos
  have hY : G.y∈U ∧ P++T=[] ∨ ((P++T).map Prod.fst).getLast?=some G.y := by
    refine hy.imp (fun hh=>⟨hh.1,?_⟩) id
    have hl := congrArg List.length hHp
    have hw := congrArg List.length hTb
    simp only [List.length_map,ancestry_length] at hl hw
    apply List.length_eq_zero_iff.mp
    have h := congrArg List.length hh.2
    simp only [List.length_append,List.length_nil] at h ⊢
    omega
  refine ⟨v,hMax,hEntered,hL,hR,hPL,?_,?_⟩
  · intro m hm
    refine ⟨hUx,hSeed,F,G.z,G.y,hLen.symm.trans hm,by simpa only [List.map_map] using hFaces,
      hD,hLab,hPos,hFM,?_,hDist,hEx,hNo⟩
    rcases hY with h|h
    · have hy0 : G.y∈([u.val,x.val]:List ℕ) := by simpa [U] using h.1
      exact List.mem_append_left _ hy0
    · have he := List.mem_of_getLast? h
      apply List.mem_append_right
      simp only [F,List.map_append,List.mem_append] at he ⊢
      tauto
  · intro hEll
    let d := (degreeForkConcat v).length-ell
    obtain ⟨_,_,hDS,hzS,hyS,hRS⟩:=degree_clipped_actual_fork_fixed_pins hi c get fuel t h a b d
      hL hR hReg U hFocus ((card_insert_le _ _).trans (by simp)) born hBorn P Q T hHp hQa hTb
      hH hA hB hD hC1 hC2 G.z G.y hz hY
    obtain ⟨_,hp₁,hp₂,_,_⟩:=degree_fork_clipped_prefix c h a b
      (actual_route _ _ _ _ _ (RareCover.pathConditions_prefix get c fuel t h a hL))
      (by
        obtain ⟨t',ht'⟩:=degree_ancestry_suffix_legal get c fuel t h a hL
        exact actual_route _ _ _ _ _ ht')
      (by
        obtain ⟨t',ht'⟩:=degree_ancestry_suffix_legal get c fuel t h b hR
        exact actual_route _ _ _ _ _ ht') d
    simp only [degree_take_min_length] at hp₁ hp₂
    rw [hp₁,hp₂] at hDS hzS hyS
    let B := degreeFixedForkPins c U (degreeForkClip d v)
    let S := F.drop d
    change degreeDagTriples B S at hDS
    change G.z∈B.toList++S.map Prod.fst at hzS
    change G.y∈B.toList++S.map Prod.fst at hyS
    have hStay {z} (hz : z∈S) : z∈F := List.mem_of_mem_drop hz
    refine ⟨S,G.z,G.y,?_,?_,hDS,?_,(fun p hp=>hPos p (hStay hp)),hzS,hyS,hDist,hEx,
      (fun p hp=>hNo p (hStay hp)),hRS⟩
    · simp only [S,d,List.length_drop]
      omega
    · simpa only [List.map_map,List.map_drop,S,d] using congrArg (List.drop d) hFaces
    · intro z hz
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hz
      exact hLab _ (List.mem_map.mpr ⟨p,hStay hp,rfl⟩)

#print axioms degree_actual_fork_has_paid_window
end
end JSP960.TerminalDegreeAdaptive
