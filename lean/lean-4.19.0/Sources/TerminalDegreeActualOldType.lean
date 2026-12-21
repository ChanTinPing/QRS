module

public import BookSingleSurvivalScaffoldClosure
@[expose] public section

/-! An eager candidate can coincide with a historical physical type only
if the current trial has already touched a historical mark in its seed
or on an *entered* ancestry. An eager-only candidate need not itself be
born, and the time estimate is never applied to that unentered read. -/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookSingleSurvival.SeedAndAncestors JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.CanonicalDefect JSP960.BookSingleSurvival.ScaffoldClosure
open scoped List
noncomputable section
variable {R T : Type*} [LinearOrder T] {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

def DegreeFocusAway (c : Call R g os L) (H : Finset ℕ) : Prop :=
  ∀ e∈(physicalCall c).focus,e.1∉H ∨ e.2∉H

theorem degree_next_focus_away
    (hi : ∀ a∈os,Eligible g a) {o : Address R g os L}
    (ho : o∈catalog o.1) (hr : Regular (physicalCall o.1))
    {z : ℕ} (hz : BornOver o z) {H : Finset ℕ} (hn : z∉H) :
    DegreeFocusAway (nextCall o) H := by
  classical
  obtain ⟨a,b,hab,hV⟩ := hz
  let o' : Op R g os L := ⟨o,ho,hr⟩
  have hp : edge a b=onePivot o' := by
    have hA : a∈faceVerts o.2.1 := by simp [hV]
    have hB : b∈faceVerts o.2.1 := by simp [hV]
    have hNE : a≠b := by
      intro he
      subst b
      have hc := faceVerts_card o.2.1
      rw [hV] at hc
      have hm : ({a,a,z}:Finset ℕ).card≤2 := by
        exact (Finset.card_le_card (show ({a,a,z}:Finset ℕ)⊆{a,z} from by simp)).trans
          (Finset.card_insert_le _ _ |>.trans (by simp))
      omega
    have hp' := Finset.mem_inter.mpr (⟨edge_mem_faceEdges_iff.mpr ⟨hA,hB,hNE⟩,hab⟩ :
      edge a b∈faceEdges o.2.1 ∧ edge a b∈(physicalCall o.1).focus)
    change edge a b∈faceEdges o'.1.2.1 ∩ (physicalCall o'.1.1).focus at hp'
    rw [pivot_single,Finset.mem_singleton] at hp'
    exact hp'
  intro e he
  have hh := new_focus_exact hi o'
  change (physicalCall (nextCall o)).focus=_ at hh
  rw [hh,←hp] at he
  obtain ⟨heF,heN⟩:=Finset.mem_sdiff.mp he
  have hx := face_edge_endpoints heF
  have hsort : edge e.1 e.2=e := by
    obtain ⟨x,y⟩:=e
    simp only [mem_faceEdges,Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at heF
    rcases heF with hh|hh|hh
    · rw [hh]; exact edge_of_le o.2.1.ab.le
    · rw [hh]; exact edge_of_le o.2.1.bc.le
    · rw [hh]; exact edge_of_le (o.2.1.ab.trans o.2.1.bc).le
  have heF' : edge e.1 e.2∈faceEdges o.2.1 := by rw [hsort]; exact heF
  have hne:= (edge_mem_faceEdges_iff.mp heF').2.2
  rw [hV] at hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx.1 with h1|h1|h1
  · rcases hx.2 with h2|h2|h2
    · exact (hne (h1.trans h2.symm)).elim
    · exact (heN (Finset.mem_singleton.mpr (by rw [←hsort,h1,h2]))).elim
    · exact Or.inr (h2.symm ▸ hn)
  · rcases hx.2 with h2|h2|h2
    · exact (heN (Finset.mem_singleton.mpr (by rw [←hsort,h1,h2,edge_comm]))).elim
    · exact (hne (h1.trans h2.symm)).elim
    · exact Or.inr (h2.symm ▸ hn)
  · exact Or.inl (h1.symm ▸ hn)

theorem degree_canonical_read_avoids_old_face
    (hi : ∀ a∈os, Eligible g a) (H : Finset ℕ)
    (c : Call R g os L) (fuel : ℕ) (t : T) (get : Address R g os L→T)
    (hr : Regular (physicalCall c)) (hRoot : DegreeFocusAway c H)
    (hBorn : ∀ v, .enter v∈(canonicalVisits c fuel t get).1 →
      ∃ z∉H,BornOver v z) :
    ∀ v, .read v∈(canonicalVisits c fuel t get).1 → ¬faceVerts v.2.1⊆H := by
  classical
  induction fuel generalizing c t with
  | zero => simp [canonicalVisits,scannerVisits]
  | succ n ih =>
    intro v hv hV
    let ord := ((catalog c).map (fun o => (o,get o))).mergeSort (fun x y=>decide (x.2≤y.2))
    let run := fun o w=>canonicalVisits (nextCall o) n w get
    change .read v∈(catalog c).map Event.read++(orderedVisits run t ord).1 at hv
    rcases List.mem_append.mp hv with hv|hv
    · obtain ⟨o,ho,he⟩:=List.mem_map.mp hv
      have h := Event.read.inj he
      subst v
      obtain ⟨hc,_,e,hE,hF⟩:=catalog_mem.mp ho
      have he': e∈(physicalCall c).focus:=by simpa only [hc] using hE
      have hh := face_edge_endpoints (mem_faceEdges.mpr hF)
      exact (hRoot e he').elim (fun hn=>hn (hV hh.1)) (fun hn=>hn (hV hh.2))
    · obtain ⟨p,hp,ht,hcase⟩:=orderedVisits_event_origin run t ord (.read v) hv
      have hsort := List.mergeSort_perm ((catalog c).map (fun o=>(o,get o))) (fun x y=>decide (x.2≤y.2))
      obtain ⟨o,ho,rfl⟩:=List.mem_map.mp (hsort.mem_iff.mp hp)
      have hc := (catalog_mem.mp ho).1
      rcases hcase with he|⟨hsub,hpath⟩
      · cases he
      · have hPath : .enter o::(run o (get o)).1 <+ (canonicalVisits c (n+1) t get).1 :=
          hpath.trans (List.sublist_append_right _ _)
        obtain ⟨z,hz,hZ⟩:=hBorn o (hPath.subset (List.mem_cons_self))
        have hKid := next_regular hi hr ho
        have hNew := degree_next_focus_away hi (by simpa only [hc] using ho) (by simpa only [hc] using hr) hZ hz
        exact ih (nextCall o) (get o) hKid hNew
          (fun q hq=>hBorn q (hPath.subset (List.mem_cons_of_mem _ hq))) v hsub hV

#print axioms degree_canonical_read_avoids_old_face
end
end JSP960.TerminalDegreeAdaptive
