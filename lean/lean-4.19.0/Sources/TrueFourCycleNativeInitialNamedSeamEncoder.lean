module

public import TrueFourCycleNativeInitialChartPaidViaCalibration
@[expose] public section

/-! The actual named seam injective tags are encoded in the
five-options-per-face roster. The physical directional edge
set determines the available host tags uniquely, independent
of the priority tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
variable {g : Graph} {L : ℕ}

def actualDirectionalHostTags (v : ℕ) (vs : Fin (L+1)↪ℕ) (i : Fin L) (d : Bool) :
    Finset (HostEdge g) := by
  classical
  exact Finset.univ.filter (fun e=>e.val∈coneIncomingCharge v vs d i)

theorem actual_direction_host_tags_card (v : ℕ) (vs : Fin (L+1)↪ℕ) (i : Fin L) (d : Bool) :
    (actualDirectionalHostTags (g:=g) v vs i d).card≤2 := by
  classical
  let A := actualDirectionalHostTags (g:=g) v vs i d
  let F := coneIncomingCharge v vs d i
  have hMap : A.image Subtype.val⊆F := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hz).2
  have hCard : (A.image Subtype.val).card=A.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hF : F.card≤2 := by
    unfold F coneIncomingCharge
    exact (Finset.card_insert_le _ _).trans (by simp)
  exact (hCard.symm.trans_le (Finset.card_le_card hMap)).trans hF

theorem actual_named_chart_tags_match_physical_set
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (i : Fin L) (dir : Bool)
    (e f : HostEdge g) (hF : ({e.val,f.val}:Finset Edge)=coneIncomingCharge v vs dir i) :
    ({e,f}:Finset (HostEdge g))=actualDirectionalHostTags v vs i dir := by
  classical
  ext a
  simp only [actualDirectionalHostTags,Finset.mem_filter,Finset.mem_univ,true_and,←hF,
    Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl) <;> simp
  · rintro (h|h)
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)

def encodeActualNamedSeam (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (S : Finset (Fin L)) (dir : S→Bool) (tag : S×Bool↪HostEdge g)
    (hF : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val) :
    namedLinePortfolio (actualDirectionalHostTags (g:=g) v vs) := by
  classical
  intro j
  exact if hj : j∈S then
    some ⟨dir ⟨j,hj⟩,
      ⟨(tag (⟨j,hj⟩,false),tag (⟨j,hj⟩,true)),by
        refine ⟨?_,actual_named_chart_tags_match_physical_set v vs j (dir ⟨j,hj⟩) _ _ (hF ⟨j,hj⟩)⟩
        intro h
        have := congrArg Prod.snd (tag.injective h)
        cases this⟩⟩
  else none

theorem encoded_actual_named_seam_recovers_each_paid_site
    (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (S : Finset (Fin L)) (dir : S→Bool) (tag : S×Bool↪HostEdge g)
    (hF : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val)
    (j : S) :
    (encodeActualNamedSeam v vs S dir tag hF j.val).map (fun z=> (z.1,z.2.val))=
      some (dir j,(tag (j,false),tag (j,true))) := by
  classical
  simp [encodeActualNamedSeam,j.property]

theorem encoded_actual_named_seam_recovers_exact_kept_set
    (v : ℕ) (vs : Fin (L+1)↪ℕ)
    (S : Finset (Fin L)) (dir : S→Bool) (tag : S×Bool↪HostEdge g)
    (hF : ∀ j,({(tag (j,false)).val,(tag (j,true)).val}:Finset Edge)=coneIncomingCharge v vs (dir j) j.val)
    (j : Fin L) :
    (encodeActualNamedSeam v vs S dir tag hF j).isSome ↔ j∈S := by
  classical
  by_cases h : j∈S <;> simp [encodeActualNamedSeam,h]

end
end JSP960.TrueFourCycle

