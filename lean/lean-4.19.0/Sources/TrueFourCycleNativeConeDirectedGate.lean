module

public import TrueFourCycleConeOnlyFaces
@[expose] public section

/-! Through the actual physical caller's parent omission, an open
planted link path has no internal turning or repeated next gate.
A genuine call cannot mistake the rim of its previous gate for a
second forward candidate. The two orientations are treated separately. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
noncomputable section

variable {L : ℕ}

def coneSpoke (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (i : Fin (L+1)) : Edge := edge v (vs i)
def coneRim (vs : Fin (L+1) ↪ ℕ) (i : Fin L) : Edge := edge (vs i.castSucc) (vs i.succ)

theorem coneSpoke_injective (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i) :
    Function.Injective (coneSpoke v vs) := by
  intro i j h
  rcases edge_eq_iff.mp h with h|h
  · exact vs.injective h.2
  · exact (hv _ h.1).elim

theorem coneSpoke_ne_coneRim (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (i : Fin (L+1)) (j : Fin L) : coneSpoke v vs i≠coneRim vs j := by
  intro h
  rcases edge_eq_iff.mp h with h|h
  · exact hv _ h.1
  · exact hv _ h.1

theorem coneRim_injective (vs : Fin (L+1) ↪ ℕ) : Function.Injective (coneRim vs) := by
  intro i j h
  rcases edge_eq_iff.mp h with h|h
  · exact Fin.ext (congrArg (fun i : Fin (L+1)=>i.val) (vs.injective h.1))
  · have h₁ := congrArg Fin.val (vs.injective h.1)
    have h₂ := congrArg Fin.val (vs.injective h.2)
    simp only [Fin.val_succ,Fin.val_castSucc] at h₁ h₂
    omega

theorem coneFace_exact_edges (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (T : Offer) (j : Fin L) (h : faceVerts T={v,vs j.castSucc,vs j.succ}) :
    faceEdges T={coneSpoke v vs j.castSucc,coneSpoke v vs j.succ,coneRim vs j} := by
  unfold coneSpoke coneRim
  exact faceEdges_eq_of_three (h.symm ▸ (by simp)) (h.symm ▸ (by simp)) (h.symm ▸ (by simp))
    (hv _) (hv _) (fun he => by
      have hj := congrArg Fin.val (vs.injective he)
      simp only [Fin.val_succ,Fin.val_castSucc] at hj
      omega)

theorem coneSpoke_incident_gate_iff (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (T : Offer) (i : Fin (L+1)) (j : Fin L) (h : faceVerts T={v,vs j.castSucc,vs j.succ}) :
    coneSpoke v vs i∈faceEdges T ↔ i=j.castSucc ∨ i=j.succ := by
  rw [coneFace_exact_edges v vs hv T j h]
  simp only [Finset.mem_insert,Finset.mem_singleton,coneSpoke_ne_coneRim v vs hv i j,or_false]
  exact or_congr (coneSpoke_injective v vs hv).eq_iff (coneSpoke_injective v vs hv).eq_iff

theorem coneRim_incident_gate_iff (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (T : Offer) (i j : Fin L) (h : faceVerts T={v,vs j.castSucc,vs j.succ}) :
    coneRim vs i∈faceEdges T ↔ i=j := by
  rw [coneFace_exact_edges v vs hv T j h]
  simp only [Finset.mem_insert,Finset.mem_singleton,
    Ne.symm (coneSpoke_ne_coneRim v vs hv j.castSucc i),
    Ne.symm (coneSpoke_ne_coneRim v vs hv j.succ i),false_or]
  exact (coneRim_injective vs).eq_iff

theorem native_cone_next_gate_forward
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {o : O} (ho : o∈P.catalog c) (prev next : Fin L)
    (hPar : (P.data c).parent=some (τ prev)) (hKind : P.kind o=τ next)
    (hF : (P.data c).focus⊆{coneSpoke v vs prev.succ,coneRim vs prev}) :
    next.val=prev.val+1 ∧
    (P.data (P.next o)).focus={coneSpoke v vs next.succ,coneRim vs next} := by
  classical
  have hNE : prev≠next := by
    intro he
    subst next
    exact (P.sound c o ho).2.1 ((congrArg some hKind).trans hPar.symm)
  obtain ⟨e,he,heT⟩ := (P.sound c o ho).2.2
  have hMember := hF he
  have hT : e∈faceEdges (τ next) := hKind ▸ mem_faceEdges.mpr heT
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMember
  have heS : e=coneSpoke v vs prev.succ := by
    refine hMember.resolve_right (fun hh=>hNE ?_)
    exact (coneRim_incident_gate_iff v vs hv (τ next) prev next (hτ next)).mp (hh ▸ hT)
  have hSp := (coneSpoke_incident_gate_iff v vs hv _ prev.succ next (hτ next)).mp (heS ▸ hT)
  have hI : prev.succ=next.castSucc := by
    refine hSp.resolve_right ?_
    intro he
    have hh : prev.val+1=next.val+1 := congrArg (fun i : Fin (L+1)=>i.val) he
    exact hNE (Fin.ext (by omega))
  have hVal := congrArg Fin.val hI
  have hSpoke : coneSpoke v vs next.castSucc∈(P.data c).focus := by rwa [←hI,←heS]
  have hNonS : coneSpoke v vs next.succ∉(P.data c).focus := by
    intro h
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hF h :
        coneSpoke v vs next.succ=coneSpoke v vs prev.succ ∨ coneSpoke v vs next.succ=coneRim vs prev) with h'|h'
    · have hh := congrArg Fin.val (coneSpoke_injective v vs hv h')
      simp only [Fin.val_succ,Fin.val_castSucc] at hh hVal
      omega
    · exact coneSpoke_ne_coneRim v vs hv _ _ h'
  have hNonR : coneRim vs next∉(P.data c).focus := by
    intro h
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hF h :
        coneRim vs next=coneSpoke v vs prev.succ ∨ coneRim vs next=coneRim vs prev) with h'|h'
    · exact coneSpoke_ne_coneRim v vs hv _ _ h'.symm
    · exact hNE (coneRim_injective vs h').symm
  refine ⟨hVal.symm,?_⟩
  rw [P.childFocus c o ho,hKind]
  change faceEdges (τ next) \ (P.data c).focus = _
  rw [coneFace_exact_edges v vs hv _ next (hτ next)]
  ext e'
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl|rfl|rfl
    · exact (hn hSpoke).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Or.inr (Or.inl rfl),hNonS⟩
    · exact ⟨Or.inr (Or.inr rfl),hNonR⟩


theorem native_cone_next_gate_backward
    {O C : Type*} {g : Graph} {os : List Offer}
    (P : Presentation O C g os) (v : ℕ) (vs : Fin (L+1) ↪ ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→Offer) (hτ : ∀ j,faceVerts (τ j)={v,vs j.castSucc,vs j.succ})
    {c : C} {o : O} (ho : o∈P.catalog c) (prev next : Fin L)
    (hPar : (P.data c).parent=some (τ prev)) (hKind : P.kind o=τ next)
    (hF : (P.data c).focus⊆{coneSpoke v vs prev.castSucc,coneRim vs prev}) :
    prev.val=next.val+1 ∧
    (P.data (P.next o)).focus={coneSpoke v vs next.castSucc,coneRim vs next} := by
  classical
  have hNE : prev≠next := by
    intro he
    subst next
    exact (P.sound c o ho).2.1 ((congrArg some hKind).trans hPar.symm)
  obtain ⟨e,he,heT⟩ := (P.sound c o ho).2.2
  have hMember := hF he
  have hT : e∈faceEdges (τ next) := hKind ▸ mem_faceEdges.mpr heT
  simp only [Finset.mem_insert,Finset.mem_singleton] at hMember
  have heS : e=coneSpoke v vs prev.castSucc := by
    refine hMember.resolve_right (fun hh=>hNE ?_)
    exact (coneRim_incident_gate_iff v vs hv (τ next) prev next (hτ next)).mp (hh ▸ hT)
  have hSp := (coneSpoke_incident_gate_iff v vs hv _ prev.castSucc next (hτ next)).mp (heS ▸ hT)
  have hI : prev.castSucc=next.succ := by
    refine hSp.resolve_left ?_
    intro he
    have hh : prev.val=next.val := congrArg (fun i : Fin (L+1)=>i.val) he
    exact hNE (Fin.ext (by omega))
  have hVal := congrArg Fin.val hI
  have hSpoke : coneSpoke v vs next.succ∈(P.data c).focus := by rwa [←hI,←heS]
  have hNonS : coneSpoke v vs next.castSucc∉(P.data c).focus := by
    intro h
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hF h :
        coneSpoke v vs next.castSucc=coneSpoke v vs prev.castSucc ∨ coneSpoke v vs next.castSucc=coneRim vs prev) with h'|h'
    · have hh := congrArg Fin.val (coneSpoke_injective v vs hv h')
      simp only [Fin.val_succ,Fin.val_castSucc] at hh hVal
      omega
    · exact coneSpoke_ne_coneRim v vs hv _ _ h'
  have hNonR : coneRim vs next∉(P.data c).focus := by
    intro h
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hF h :
        coneRim vs next=coneSpoke v vs prev.castSucc ∨ coneRim vs next=coneRim vs prev) with h'|h'
    · exact coneSpoke_ne_coneRim v vs hv _ _ h'.symm
    · exact hNE (coneRim_injective vs h').symm
  refine ⟨hVal,?_⟩
  rw [P.childFocus c o ho,hKind]
  change faceEdges (τ next) \ (P.data c).focus = _
  rw [coneFace_exact_edges v vs hv _ next (hτ next)]
  ext e'
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨h,hn⟩
    rcases h with rfl|rfl|rfl
    · exact Or.inl rfl
    · exact (hn hSpoke).elim
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨Or.inl rfl,hNonS⟩
    · exact ⟨Or.inr (Or.inr rfl),hNonR⟩


end
end JSP960.TrueFourCycle

