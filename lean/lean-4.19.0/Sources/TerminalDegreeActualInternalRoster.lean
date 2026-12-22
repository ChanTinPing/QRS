module

public import TerminalDegreeCanonicalEntryCount
public import TerminalDegreeRealForkWindow
public import TerminalDegreePrivateForkMass
@[expose] public section

/-! A deterministic feasible roster for the actual private defect.
Feasibility only asks that the two chronological paths occur on
some private tape. Thus cut calibration applies to every counted
code, without imposing geometric constraints on the hidden clocks. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Set JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors PathLayout
open CanonicalDefect Chronological SeedOrigin ActualSpines LongBin DefectPaths
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_path_condition_length
    (c : Call R g os L) (fuel : ℕ) (t : ℝ) (get : Address R g os L→ℝ)
    (p : List (OfferType os)) (hP : pathConditions get fuel c t p) : p.length≤fuel := by
  induction p generalizing c fuel t with
  | nil => simp
  | cons x p ih =>
    cases fuel with
    | zero => exact hP.elim
    | succ n => simpa using Nat.succ_le_succ (ih (nextCall (c,x)) n (get (c,x)) hP.2)

theorem degree_ancestry_depth_le_visit_count (r : R) (f : Finset (HostEdge g))
    (p : List (OfferType os)) (hCap : p.length≤L+1)
    (tr : List (Event (Address R g os L))) (hN : tr.Nodup)
    (hEnter : ∀ o∈ancestryAddresses (rootCall r f) p,Event.enter o∈tr) :
    p.length≤tr.countP degreeEntryBit := by
  classical
  rw [←degree_trace_entry_card_eq_count tr hN]
  let P := (ancestryAddresses (rootCall (L:=L) r f) p).map some
  have hP : P.Nodup := (degree_ancestry_word_nodup r f p hCap).map (fun _ _ h=>Option.some.inj h)
  have hSub : P.toFinset⊆degreeTraceEntries tr := by
    intro z hz
    obtain ⟨o,ho,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hz)
    let keep : Event (Address R g os L)→Option (Option (Address R g os L))
      | .enter a=>some (some a)
      | .read _=>none
    have hMem : some o∈tr.filterMap keep := List.mem_filterMap.mpr ⟨_,hEnter o ho,rfl⟩
    have hTmp := List.mem_toFinset.mpr hMem
    convert hTmp using 1
    unfold degreeTraceEntries
    congr 2
    exact Subsingleton.elim _ _
  have h := Finset.card_le_card hSub
  rw [List.toFinset_card_of_nodup hP,List.length_map,ancestry_length] at h
  exact h

def degreeInternalForkRoster
    (n ell J fuel : ℕ) (u x : Fin n) (r : R) (f : Finset (HostEdge g))
    (a b c : ℕ) : Finset (DegreeForkWords os) := by
  classical
  let cr := rootCall (os:=os) (L:=L) r f
  exact (degreeForkPrefixes cr a b c).filter (fun p=>
    0<a+b+c ∧ a+b≤J ∧ a+c≤J ∧
    DegreeLegalFork cr p ∧
    (∃ get : Address R g os L→ℝ,pathConditions get fuel cr 1 (p.1++p.2.1) ∧ pathConditions get fuel cr 1 (p.1++p.2.2)) ∧
    (a+b+c<ell→∀ m,a+b+c=m+1→DegreeShortForkChart g u x m ((degreeForkConcat p).map Subtype.val)) ∧
    (ell≤a+b+c→DegreeLateForkChart g n ell (degreeFixedForkPins cr {u.val,x.val} (degreeForkClip (a+b+c-ell) p))
      (((degreeForkConcat p).drop (a+b+c-ell)).map Subtype.val)))

theorem degree_internal_fork_roster_spec
    (n ell J fuel : ℕ) (u x : Fin n) (r : R) (f : Finset (HostEdge g))
    (a b c : ℕ) (p : DegreeForkWords os) :
    p∈degreeInternalForkRoster (L:=L) n ell J fuel u x r f a b c ↔
    let cr := rootCall (os:=os) (L:=L) r f
    (p.1∈routes cr a ∧ p.2.1∈routes (follow cr p.1) b ∧ p.2.2∈routes (follow cr p.1) c) ∧
    0<a+b+c ∧ a+b≤J ∧ a+c≤J ∧ DegreeLegalFork cr p ∧
    (∃ get : Address R g os L→ℝ,pathConditions get fuel cr 1 (p.1++p.2.1) ∧ pathConditions get fuel cr 1 (p.1++p.2.2)) ∧
    (a+b+c<ell→∀ m,a+b+c=m+1→DegreeShortForkChart g u x m ((degreeForkConcat p).map Subtype.val)) ∧
    (ell≤a+b+c→DegreeLateForkChart g n ell (degreeFixedForkPins cr {u.val,x.val} (degreeForkClip (a+b+c-ell) p))
      (((degreeForkConcat p).drop (a+b+c-ell)).map Subtype.val)) := by
  classical
  unfold degreeInternalForkRoster
  dsimp only
  rw [mem_filter]
  exact and_congr (degree_mem_fork_prefixes ..) Iff.rfl

/-- A true internal extra before any excessive total count is witnessed
by a code of the actual bounded-depth analytic roster. -/
theorem degree_internal_fork_actual_cover
    (hi : ∀ T∈os,Eligible g T) (r : R) (f : Finset (HostEdge g))
    (fuel J : ℕ) (hFuel : fuel≤L+1) (get : Address R g os L→ℝ)
    (pre post : List (Event (Op R g os L))) (q : Op R g os L)
    (split : DegreeTrace (rootCall r f) fuel 1 get=pre.map CanonicalDefect.erase ++ Event.enter q.1::post.map CanonicalDefect.erase)
    (hN : (DegreeTrace (rootCall r f) fuel 1 get).Nodup)
    (hCap : (DegreeTrace (rootCall r f) fuel 1 get).countP degreeEntryBit≤J)
    (G : ExtraAt (spec hi (·=rootCall r f)) pre.reverse q)
    (n ell : ℕ) (u x : Fin n) (hUx : u≠x)
    (hSeed : edge u.val x.val∈g.toFinset)
    (hO : Origin {edge u.val x.val} ({u.val,x.val}:Finset ℕ) G.before.state)
    (hF : (physicalCall (rootCall (os:=os) (L:=L) r f)).focus={edge u.val x.val})
    (hg : ∀ e∈g.toFinset,e.1<n ∧ e.2<n) :
    ∃ a<J+1,∃ b<J+1,∃ c<J+1,∃ p∈degreeInternalForkRoster (L:=L) n ell J fuel u x r f a b c,
      pathConditions get fuel (rootCall r f) 1 (p.1++p.2.1) ∧
      pathConditions get fuel (rootCall r f) 1 (p.1++p.2.2) := by
  classical
  let U : Finset ℕ := {u.val,x.val}
  let t := rootCall (os:=os) (L:=L) r f
  let tr := DegreeTrace t fuel 1 get
  have hRegular : Regular (physicalCall t) := Or.inl ⟨rfl,by simp [t,hF]⟩
  have hFocus : focusInside t U := by
    intro e he
    rw [hF] at he
    obtain rfl:=mem_singleton.mp he
    rcases le_total u.val x.val with h|h
    · simp [U,edge_of_le h]
    · simp [U,edge_comm u.val x.val,edge_of_le h]
  have hInitial (v) (hv : v∈U) : v∈G.before.state.known ∧ G.before.state.data.rank v=0 := by
    let B := G.before.state
    have he : edge u.val x.val∈B.data.seed := by rw [hO.1]; simp
    have hk := B.ordinaryKnown _ (B.data.seedOrdinary he)
    have hr := B.data.seedInitial _ he
    rcases (show v=u.val∨v=x.val from by simpa [U] using hv) with rfl|rfl
    · rcases le_total u.val x.val with h|h
      · rw [edge_of_le h] at hk hr
        exact ⟨hk.1,hr.1⟩
      · rw [edge_comm u.val x.val,edge_of_le h] at hk hr
        exact ⟨hk.2,hr.2⟩
    · rcases le_total u.val x.val with h|h
      · rw [edge_of_le h] at hk hr
        exact ⟨hk.2,hr.2⟩
      · rw [edge_comm u.val x.val,edge_of_le h] at hk hr
        exact ⟨hk.1,hr.1⟩
  obtain ⟨p,hMax,hEnter,hL,hR,hP,hShort,hLong⟩:=
    degree_actual_fork_has_paid_window hi r f fuel hFuel 1 get pre post q split hN G
      {edge u.val x.val} n ell u x hUx hSeed hO hInitial hRegular hFocus hg
  have hLeft := (degree_path_condition_length t fuel 1 get _ hL).trans hFuel
  have hRight := (degree_path_condition_length t fuel 1 get _ hR).trans hFuel
  have hD₁ := (degree_ancestry_depth_le_visit_count r f _ hLeft tr hN
    (fun o ho=>hEnter o (List.mem_append_left _ ho))).trans hCap
  have hD₂ := (degree_ancestry_depth_le_visit_count r f _ hRight tr hN
    (fun o ho=>hEnter o (List.mem_append_right _ ho))).trans hCap
  have hpL : p.1.length+p.2.1.length≤J := by simpa using hD₁
  have hpR : p.1.length+p.2.2.length≤J := by simpa using hD₂
  refine ⟨p.1.length,by omega,p.2.1.length,by omega,p.2.2.length,by omega,p,?_,hL,hR⟩
  have hbL := actual_route _ _ _ _ _ hL
  have hbR := actual_route _ _ _ _ _ hR
  have hR₁ := (degree_append_route_iff t p.1 p.2.1).mp (by simpa only [List.length_append] using hbL)
  have hR₂ := (degree_append_route_iff t p.1 p.2.2).mp (by simpa only [List.length_append] using hbR)
  apply (degree_internal_fork_roster_spec ..).mpr
  refine ⟨⟨hR₁.1,hR₁.2,hR₂.2⟩,?_,hpL,hpR,⟨hMax,hLeft,hRight,hbL,hbR⟩,⟨get,hL,hR⟩,?_,?_⟩
  · simpa only [degreeForkConcat,List.length_append] using hP
  · intro _ m hm
    exact hShort m (by simpa only [degreeForkConcat,List.length_append] using hm)
  · simpa only [degreeForkConcat,List.length_append] using hLong

#print axioms degree_internal_fork_actual_cover
end
end JSP960.TerminalDegreeAdaptive
