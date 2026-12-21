module

public import TerminalDegreeForkFreshRoster
public import TerminalDegreeActualForkChains
public import TerminalDegreePhysicalExtraResource
@[expose] public section

/-! The true first internal corruption now produces one common physical
DAG witness, with positive resources, exact marked endpoints and
distinct labels. Paths are still the literal priority-clock paths. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
open CanonicalDefect Chronological SeedOrigin ActualSpines
open scoped List
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address R g os L) := Classical.decEq _

theorem degree_first_extra_actual_counted_fork
    (hi : ∀ T∈os,Eligible g T) (r : R) (f : Finset (HostEdge g))
    (fuel : ℕ) (hFuel : fuel≤L+1) (t : ℝ) (get : Address R g os L→ℝ)
    (pre post : List (Event (Op R g os L))) (q : Op R g os L)
    (split : DegreeTrace (rootCall r f) fuel t get=pre.map CanonicalDefect.erase ++ Event.enter q.1::post.map CanonicalDefect.erase)
    (hN : (DegreeTrace (rootCall r f) fuel t get).Nodup)
    (G : ExtraAt (spec hi (·=rootCall r f)) pre.reverse q)
    (seed : Finset Edge) (U : Finset ℕ) (hO : Origin seed U G.before.state)
    (hInitial : ∀ v∈U,v∈G.before.state.known ∧ G.before.state.data.rank v=0)
    (hReg : Regular (physicalCall (rootCall (os:=os) (L:=L) r f))) (hFocus : focusInside (rootCall (os:=os) (L:=L) r f) U) :
    ∃ (h a b : List (OfferType os)) (P Q T : List (ℕ×ℕ×ℕ)) (born : Address R g os L→ℕ),
      (∀ u : List (OfferType os),u <+: h++a→u <+: h++b→u <+: h) ∧
      (∀ o∈ancestryAddresses (rootCall r f) (h++a)++ancestryAddresses (rootCall r f) (h++b),
        Event.enter o∈DegreeTrace (rootCall r f) fuel t get) ∧
      (∀ o∈ancestryAddresses (rootCall r f) (h++a)++ancestryAddresses (rootCall r f) (h++b),BornOver o (born o)) ∧
      P.map Prod.fst=(ancestryAddresses (rootCall r f) h).map born ∧
      Q.map Prod.fst=(ancestryAddresses (follow (rootCall r f) h) a).map born ∧
      T.map Prod.fst=(ancestryAddresses (follow (rootCall r f) h) b).map born ∧
      degreeAncestryChain (degreeTripleParent (P++Q++T)) ((P++Q).map Prod.fst) ∧
      degreeAncestryChain (degreeTripleParent (P++Q++T)) ((P++T).map Prod.fst) ∧
      pathConditions get fuel (rootCall r f) t (h++a) ∧
      pathConditions get fuel (rootCall r f) t (h++b) ∧
      h.map (faceVerts ∘ Subtype.val)=P.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      a.map (faceVerts ∘ Subtype.val)=Q.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      b.map (faceVerts ∘ Subtype.val)=T.map (fun x=>{x.1,x.2.1,x.2.2}) ∧
      degreeDagTriples U (P++Q++T) ∧
      (∀ v∈P++Q++T,edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset) ∧
      ((P++Q).map Prod.fst).getLast?=some G.z ∧
      ((G.y∈U ∧ h++b=[]) ∨ ((P++T).map Prod.fst).getLast?=some G.y) ∧
      edge G.z G.y∈g.toFinset ∧ G.z≠G.y ∧
      (∀ v∈P++Q++T,¬(G.z∈({v.1,v.2.1,v.2.2}:Finset ℕ) ∧ G.y∈({v.1,v.2.1,v.2.2}:Finset ℕ))) := by
  classical
  let c := rootCall (L:=L) (os:=os) r f
  obtain ⟨p,s,z,hP,hS,hCp,hCs,hLast,hz,hZ,hBorn,_,hUF,hOwn,_,hY⟩ :=
    degree_single_defect_spines_exact_births hi c fuel t get pre post q split hN G seed U hO hInitial
  obtain ⟨h,a,b,ha,hb,hCommon⟩:=pair_paths_share_exact_stem p s
  subst p
  subst s
  have hF := degree_fork_births_fresh r f h a b (hP.trans hFuel) (hS.trans hFuel)
    (fun p hp hq=>(hCommon p).mp ⟨hp,hq⟩) z U hZ hUF
  obtain ⟨P,Q,T,hHp,hQa,hTb,hH,hA,hB,hD,hCA,hCB,hPos⟩:=
    degree_ancestry_actual_fork_parent_chains hi c get fuel t h a b hCp hCs hReg U hFocus z hBorn hF
  obtain ⟨hEx,hDistinct,hNo⟩ :=
    degree_extra_not_in_selected_faces hi c pre.reverse q G _ z hOwn
  refine ⟨h,a,b,P,Q,T,z,(fun p hp hq=>(hCommon p).mp ⟨hp,hq⟩),?_,hBorn,hHp,hQa,hTb,hCA,hCB,hCp,hCs,hH,hA,hB,hD,hPos,?_,?_,hEx,hDistinct,?_⟩
  · intro o ho
    rw [split]
    by_cases hq : o=q.1
    · exact List.mem_append_right _ (by simp [hq])
    have hM : o∈(DegreeSpineCodes c (h++a) (h++b)).toFinset.erase q.1 :=
      mem_erase.mpr ⟨hq,List.mem_toFinset.mpr ho⟩
    obtain ⟨hz,hz'⟩:=hOwn o hM
    have hh := (G.before.owners.birth (z o) hz).occPast
    have he : Event.enter (G.before.owners.birth (z o) hz).occ∈pre :=
      List.mem_reverse.mp ((entered_mem _ _).mp hh)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,he,congrArg Event.enter hz'⟩)
  · rw [List.map_append,hHp,hQa,←List.map_append,←degree_ancestry_append]
    simp [List.getLast?_map,hLast,hz]
  · rcases hY with hh|⟨o,ho,hY⟩
    · exact Or.inl hh
    · right
      rw [List.map_append,hHp,hTb,←List.map_append,←degree_ancestry_append]
      simp [List.getLast?_map,ho,hY]
  · intro v hv
    have hg : {v.1,v.2.1,v.2.2}∈(h++a++b).map (faceVerts ∘ Subtype.val) := by
      rw [List.map_append,List.map_append,hH,hA,hB,←List.map_append,←List.map_append]
      exact List.mem_map.mpr ⟨v,hv,rfl⟩
    obtain ⟨C,hC,hFace⟩:=List.mem_map.mp hg
    have hPath : C∈h++a ∨ C∈h++b := by
      simp only [List.mem_append] at hC ⊢
      tauto
    have hAddr : ∃ o∈DegreeSpineCodes c (h++a) (h++b),o.2=C := by
      rcases hPath with hC|hC
      · obtain ⟨j,hJ,hEq⟩:=List.getElem_of_mem hC
        let o := addressAt c (h++a) ⟨j,hJ⟩
        have hm : o∈ancestryAddresses c (h++a) := by
          dsimp only [o]
          rw [←ancestry_addressAt c (h++a) ⟨j,hJ⟩]
          exact List.getElem_mem _
        exact ⟨o,List.mem_append_left _ hm,hEq⟩
      · obtain ⟨j,hJ,hEq⟩:=List.getElem_of_mem hC
        let o := addressAt c (h++b) ⟨j,hJ⟩
        have hm : o∈ancestryAddresses c (h++b) := by
          dsimp only [o]
          rw [←ancestry_addressAt c (h++b) ⟨j,hJ⟩]
          exact List.getElem_mem _
        exact ⟨o,List.mem_append_right _ hm,hEq⟩
    obtain ⟨o,ho,hEq⟩:=hAddr
    rw [←hFace,←hEq]
    exact hNo o (List.mem_toFinset.mpr ho)

#print axioms degree_first_extra_actual_counted_fork
end
end JSP960.TerminalDegreeAdaptive
