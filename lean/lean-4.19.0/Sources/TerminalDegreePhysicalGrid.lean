module

public import TerminalDegreeNativeBracket
public import TerminalDegreeExactPhysicalAnswer
public import BookSingleSurvivalPrefixMixture
@[expose] public section

/-! Physically label the prefix and terminal graphs by Fin N. The
grid proxy reads only physical offer clocks; fake checkpoints are
not part of the target random graph. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.Reference CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {L N : ℕ}
local instance : DecidableEq (Address Unit g os L) := Classical.decEq _
local instance (O : Type*) : DecidableEq (Event O) := Classical.decEq _
local instance (r m : ℕ) : DecidableEq (DegreeDriverRecord g os L r m) := Classical.decEq _

def degreePhysicalGraph (N : ℕ) (g : Graph) : SimpleGraph (Fin N) where
  Adj u v := u≠v ∧ edge u.val v.val∈g.toFinset
  symm := ⟨fun u v h =>
    ⟨h.1.symm, by simpa only [edge_comm v.val u.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (N : ℕ) (g : Graph) : DecidableRel (degreePhysicalGraph N g).Adj :=
  fun u v=>inferInstanceAs (Decidable (u≠v ∧ edge u.val v.val∈g.toFinset))

theorem degree_physical_site_iff (g : Graph) (u v : Fin N) :
    v∈degreeSite (degreePhysicalGraph N g) u ↔ u≠v ∧ edge u.val v.val∈g.toFinset := by
  simp [degreeSite,hostHits,degreePhysicalGraph]

def degreeGridFocus (g : Graph) (e : Edge) : Finset (HostEdge g) :=
  if h : e∈g.toFinset then {⟨e,h⟩} else ∅

theorem degree_grid_focus_physical {e : Edge} (he : e∈g.toFinset) :
    physicalFocus (degreeGridFocus g e)={e} := by
  rw [degreeGridFocus,dite_eq_left he]
  simp [physicalFocus]

def degreeGridCall (g : Graph) (os : List Offer) (L : ℕ) {N : ℕ} (u v : Fin N) :
    Call Unit g os L :=
  rootCall () (degreeGridFocus g (edge u.val v.val))

def degreeGridBit (g : Graph) (os : List Offer) (L m fuel : ℕ)
    (z : OfferType os→Fin (m+1)) (e : Edge) : Bool :=
  (canonicalVisits (rootCall (L:=L) () (degreeGridFocus g e)) fuel
    (Fin.last (m+1)) (fun o=>Fin.castSucc (z o.2))).2

def degreePhysicalProxy (N : ℕ) (g : Graph) (os : List Offer) (L m fuel : ℕ)
    (z : OfferType os→Fin (m+1)) : SimpleGraph (Fin N) where
  Adj u v := (degreePhysicalGraph N g).Adj u v ∧ degreeGridBit g os L m fuel z (edge u.val v.val)=true
  symm := ⟨fun u v h =>
    ⟨(degreePhysicalGraph N g).adj_symm h.1,
      by simpa only [edge_comm v.val u.val] using h.2⟩⟩
  loopless := ⟨fun u h => (degreePhysicalGraph N g).loopless.irrefl u h.1⟩

instance (N : ℕ) (g : Graph) (os : List Offer) (L m fuel : ℕ) (z : OfferType os→Fin (m+1)) :
    DecidableRel (degreePhysicalProxy N g os L m fuel z).Adj :=
  fun u v=>inferInstanceAs (Decidable ((degreePhysicalGraph N g).Adj u v ∧
    degreeGridBit g os L m fuel z (edge u.val v.val)=true))

theorem degree_physical_proxy_below (N : ℕ) (g : Graph) (os : List Offer) (L m fuel : ℕ)
    (z : OfferType os→Fin (m+1)) : degreePhysicalProxy N g os L m fuel z≤degreePhysicalGraph N g :=
  fun _ _ h=>h.1

theorem degree_physical_grid_path_bracket
    (g : Graph) (os : List Offer) (L m R fuel J : ℕ) {N : ℕ}
    (u : Fin N) (z : DegreeDriverKey g os L R→Fin (m+1)) (s : Path (Fin N) R) :
    let audit := degreePathAudit (degreeDriverRun ((degreePhysicalGraph N g).Adj u)
      (degreeGridCall g os L u) fuel J) z R [] s
    let mark := fun v=>decide ((degreePhysicalProxy N g os L m fuel (fun t=>z (Sum.inl t))).Adj u v)
    degreeTrialCount (fun _ v=>degreeLowerCertificate v.2.2) R [] audit≤
      terminalTruthTrialCount (fun _=>mark) R (z,s) ∧
    terminalTruthTrialCount (fun _=>mark) R (z,s)≤
      degreeTrialCount (fun _ v=>degreeUpperCertificate v.2.2) R [] audit := by
  dsimp only
  let mark := fun v=>decide ((degreePhysicalProxy N g os L m fuel (fun t=>z (Sum.inl t))).Adj u v)
  have hs (v : Fin N) (h : (degreePhysicalGraph N g).Adj u v) :
      (canonicalVisits (degreeGridCall g os L u v) fuel (Fin.last (m+1))
        (fun o=>Fin.castSucc (z (Sum.inl o.2)))).2=mark v := by
    change degreeGridBit g os L m fuel (fun t=>z (Sum.inl t)) (edge u.val v.val)=_
    simp only [mark,degreePhysicalProxy,h,true_and]
    cases degreeGridBit g os L m fuel (fun t=>z (Sum.inl t)) (edge u.val v.val) <;> rfl
  have hn (v : Fin N) (h : ¬(degreePhysicalGraph N g).Adj u v) : mark v=false := by
    simp [mark,degreePhysicalProxy,h]
  exact degree_aligned_counts_bracket mark _ _ R [] [] s _
    (degree_driver_path_bracket ((degreePhysicalGraph N g).Adj u) (degreeGridCall g os L u)
      fuel J z mark hs hn R [] s)

theorem degree_physical_proxy_chamber {m fuel : ℕ}
    (hi : ∀ T∈os,Eligible g T) (hg : g.Nodup) (hf : Fintype.card (OfferType os)≤fuel)
    (e : GridRank (OfferType os)) (z : OfferType os→Fin (m+1)) (he : gridChamber e z) :
    degreePhysicalProxy N g os L m fuel z=
      degreePhysicalGraph N (scan g (List.ofFn (fun i=>(e i).1))).1 := by
  classical
  ext u v
  change ((u≠v ∧ edge u.val v.val∈g.toFinset) ∧ _)↔(u≠v ∧ _)
  have hMono : StrictMono ((fun a=>Fin.castSucc (z a))∘e) := by
    intro a b hab
    exact Fin.castSucc_lt_castSucc_iff.mpr (he hab)
  constructor
  · intro h
    have hb := (degree_actual_ordered_raw_answer hi hg e (fun a=>Fin.castSucc (z a))
      hMono (Fin.last (m+1)) (fun _=>Fin.castSucc_lt_last _) fuel hf ()
      (fun _=>degreeGridFocus g (edge u.val v.val))).mp h.2
    exact ⟨h.1.1,List.mem_toFinset.mpr (hb _ (by
      rw [degree_grid_focus_physical h.1.2]; simp))⟩
  · intro h
    have hm : edge u.val v.val∈g.toFinset :=
      List.mem_toFinset.mpr (mem_of_mem_scan _ _ (List.mem_toFinset.mp h.2))
    refine ⟨⟨h.1,hm⟩,(degree_actual_ordered_raw_answer hi hg e (fun a=>Fin.castSucc (z a))
      hMono (Fin.last (m+1)) (fun _=>Fin.castSucc_lt_last _) fuel hf ()
      (fun _=>degreeGridFocus g (edge u.val v.val))).mpr ?_⟩
    simpa only [degree_grid_focus_physical hm,mem_singleton,forall_eq] using List.mem_toFinset.mp h.2

#print axioms degree_physical_grid_path_bracket
#print axioms degree_physical_proxy_chamber
end
end JSP960.TerminalDegreeAdaptive
