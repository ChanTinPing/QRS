module

public import TrueFourCycleNativeSeparateEffectiveCoreAnneal
@[expose] public section

/-! Decoding the named section of the actual fixed chart is
deterministic. In particular a proof of row positivity does
not allow selecting a new direction, assigning a different
pair of resource tags, or recalibrating its milestone clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival
noncomputable section
variable {g : Graph} {L : ℕ}

def decodedInitialKept (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (C : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs)) : Finset (Fin L) :=
  Finset.univ.filter (fun j=>(C j).isSome)

def decodedInitialNamedSite (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (C : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs))
    (j : decodedInitialKept v vs C) :
    Σ b : Bool,directedNamedTagPairs (actualDirectionalHostTags (g:=g) v vs j.val b) :=
  (C j.val).get ((Finset.mem_filter.mp j.property).2)

def decodedInitialDirection (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (C : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs))
    (j : decodedInitialKept v vs C) : Bool :=
  (decodedInitialNamedSite v vs C j).1

def decodedInitialTags (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (C : namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs))
    (j : decodedInitialKept v vs C×Bool) : HostEdge g :=
  let a := (decodedInitialNamedSite v vs C j.1).2.val
  if j.2 then a.2 else a.1

theorem actual_initial_encoded_kept_eq (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (S : Finset (Fin L)) (dir : S→Bool) (tag : S×Bool↪HostEdge g)
    (hF : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val) :
    decodedInitialKept v vs (encodeActualNamedSeam v vs S dir tag hF)=S := by
  ext j
  exact (by
    simp only [decodedInitialKept,Finset.mem_filter,Finset.mem_univ,true_and]
    exact encoded_actual_named_seam_recovers_exact_kept_set v vs S dir tag hF j)

theorem actual_initial_encoded_marks_recover_original_directions_and_tags
    (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (S : Finset (Fin L)) (dir : S→Bool) (tag : S×Bool↪HostEdge g)
    (hF : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val)
    (j : S) (e : decodedInitialKept v vs (encodeActualNamedSeam v vs S dir tag hF))
    (hE : e.val=j.val) :
    decodedInitialDirection v vs (encodeActualNamedSeam v vs S dir tag hF) e=dir j ∧
    ∀ b,decodedInitialTags v vs (encodeActualNamedSeam v vs S dir tag hF) (e,b)=tag (j,b) := by
  classical
  let C := encodeActualNamedSeam v vs S dir tag hF
  have he : (C e.val).map (fun z=>(z.1,z.2.val))=some (dir j,(tag (j,false),tag (j,true))) := by
    rw [hE]
    exact encoded_actual_named_seam_recovers_each_paid_site v vs S dir tag hF j
  have hSite : ((decodedInitialNamedSite v vs C e).1,(decodedInitialNamedSite v vs C e).2.val)=
      (dir j,(tag (j,false),tag (j,true))) := by
    have hG : C e.val=some (decodedInitialNamedSite v vs C e) :=
      Option.eq_some_of_isSome ((Finset.mem_filter.mp e.property).2)
    rw [hG] at he
    exact Option.some.inj he
  refine ⟨congrArg Prod.fst hSite,?_⟩
  intro b
  cases b
  · exact congrArg (fun z : Bool×(HostEdge g×HostEdge g)=>z.2.1) hSite
  · exact congrArg (fun z : Bool×(HostEdge g×HostEdge g)=>z.2.2) hSite

end
end JSP960.TrueFourCycle

