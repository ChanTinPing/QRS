module

public import CriticalQueryTrueResidualSimplePathsManyBirthFresh
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open BookSingleSurvival Catalog Visits BirthLedger OwnerLedger Chronological CanonicalDefect
open RegisteredSupport ScaffoldClosure SeedOrigin ActualShapeLabels PriorCompetition VisitUnique DefectPaths
open scoped List
universe u
noncomputable section
variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
theorem actual_birth_labels_owned
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L → Prop)
    {rev : List (Event (Op Root g os L))} {q : Op Root g os L}
    (G : ExtraAt (spec hinit roots) rev q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hInitial : ∀ x∈U,x∈G.before.state.known ∧ G.before.state.data.rank x=0)
    (A : Finset (Address Root g os L))
    (hRoster : ∀ a ∈ A, a ≠ q.1 → ∃ o : Op Root g os L,
      o.1 = a ∧ .enter o ∈ rev ∧ o ∈ words rev)
    (hOther : G.before.state.data.rank G.y = 0 ∨
      ∃ h : 0 < G.before.state.data.rank G.y, (G.before.owners.birth G.y h).occ.1 ∈ A) :
    ∃ labels : Address Root g os L → Nat,
      labels q.1 = G.z ∧ Set.InjOn labels (↑A : Set (Address Root g os L)) ∧
      (∀ a ∈ A, BornOver a (labels a)) ∧
      G.y ∈ U ∪ A.image labels ∧ (∀ a∈A,labels a∉U) ∧
      (∀ o∈A.erase q.1,∃ h : 0<G.before.state.data.rank (labels o),
        (G.before.owners.birth (labels o) h).occ.1=o) := by
  classical
  let S := G.before
  have hOld (a : {a // a ∈ A.erase q.1}) :
      ∃ (z : Nat) (hz : 0 < S.state.data.rank z),
        (S.owners.birth z hz).occ.1 = a.1 ∧ BornOver a.1 z := by
    obtain ⟨hne,ha⟩ := Finset.mem_erase.mp a.2
    obtain ⟨o,ho,hEntry,hRead⟩ := hRoster a.1 ha hne
    obtain ⟨z,hz,hOcc,hB⟩ := chronological_bornOver hinit roots S o hEntry hRead
    exact ⟨z,hz,(congrArg Subtype.val hOcc).trans ho,ho ▸ hB⟩
  choose z hz hPos hBorn using hOld
  let labels : Address Root g os L → Nat := fun a =>
    if ha : a ∈ A.erase q.1 then z ⟨a,ha⟩ else G.z
  have hlabel : labels q.1 = G.z := by simp [labels]
  have hadd (a : Address Root g os L) (ha : a ∈ A.erase q.1) :
      labels a = z ⟨a,ha⟩ := dite_eq_left ha
  have hno (a : {a // a ∈ A.erase q.1}) : z a ≠ G.z :=
    fun hh => G.zNew (hh ▸ S.owners.rankKnown (z a) (hz a))
  refine ⟨labels,hlabel,?_ ,?_ ,?_,?_,?_⟩
  · intro a ha b hb heq
    change a ∈ A at ha
    change b ∈ A at hb
    by_cases hA : a = q.1
    · subst a
      by_cases hB : b = q.1
      · exact hB.symm
      · have hp := Finset.mem_erase.mpr ⟨hB,hb⟩
        rw [hlabel,hadd b hp] at heq
        exact (hno ⟨b,hp⟩ heq.symm).elim
    · have hp := Finset.mem_erase.mpr ⟨hA,ha⟩
      by_cases hB : b = q.1
      · subst b
        rw [hadd a hp,hlabel] at heq
        exact (hno ⟨a,hp⟩ heq).elim
      · have hq' := Finset.mem_erase.mpr ⟨hB,hb⟩
        rw [hadd a hp,hadd b hq'] at heq
        let getOcc (w : Nat) : Option (Address Root g os L) :=
          if h : 0 < S.state.data.rank w then some (S.owners.birth w h).occ.1 else none
        have hh := congrArg getOcc heq
        apply Option.some.inj
        simpa only [getOcc,dite_eq_left (hz ⟨a,hp⟩),dite_eq_left (hz ⟨b,hq'⟩),
          hPos ⟨a,hp⟩,hPos ⟨b,hq'⟩] using hh
  · intro a ha
    by_cases hh : a = q.1
    · subst a
      rw [hlabel]
      exact defective_bornOver hinit roots G
    · have hp := Finset.mem_erase.mpr ⟨hh,ha⟩
      rw [hadd a hp]
      exact hBorn ⟨a,hp⟩
  · rcases hOther with hh | ⟨hy,hmem⟩
    · exact Finset.mem_union_left _ (hOrigin.2 _ G.yOld hh)
    · let a := (S.owners.birth G.y hy).occ
      have hNe : a.1 ≠ q.1 := by
        intro hh
        have hqEq : a = q := Subtype.ext hh
        have hv := (S.owners.birth G.y hy).vertices
        rw [show (S.owners.birth G.y hy).occ = a by rfl,hqEq,G.vertices] at hv
        have hZ : G.z ∈ ({(S.owners.birth G.y hy).a,(S.owners.birth G.y hy).b,G.y} : Finset Nat) :=
          hv ▸ (by simp)
        apply G.zNew
        simp only [Finset.mem_insert,Finset.mem_singleton] at hZ
        rcases hZ with hh | hh | hh
        · exact hh.symm ▸ (S.owners.birth G.y hy).aOld
        · exact hh.symm ▸ (S.owners.birth G.y hy).bOld
        · exact hh.symm ▸ G.yOld
      have hp : a.1 ∈ A.erase q.1 := Finset.mem_erase.mpr ⟨hNe,hmem⟩
      have hEq : (S.owners.birth (z ⟨a.1,hp⟩) (hz ⟨a.1,hp⟩)).occ =
          (S.owners.birth G.y hy).occ := Subtype.ext (hPos ⟨a.1,hp⟩)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨a.1,hmem,(hadd a.1 hp).trans (same_recorded_birth S.owners _ _ hEq)⟩)

  · intro a ha hU
    by_cases hh : a=q.1
    · subst a
      rw [hlabel] at hU
      exact G.zNew (hInitial _ hU).1
    · have hp := Finset.mem_erase.mpr ⟨hh,ha⟩
      rw [hadd a hp] at hU
      have h := (hInitial _ hU).2
      exact (Nat.lt_irrefl 0) (h ▸ hz ⟨a,hp⟩)

  · intro a ha
    rw [hadd a ha]
    exact ⟨hz ⟨a,ha⟩,hPos ⟨a,ha⟩⟩

variable {plan : List (Call Root g os L × ℝ)} {fuel : ℕ} {get : Address Root g os L→ℝ}

theorem short_actual_roster_owned
    (hinit : ∀ T ∈ os, Eligible g T) (roots : Call Root g os L→Prop)
    (row : Call Root g os L × ℝ) (hrow : row∈plan)
    (pre post : List (Event (Op Root g os L))) (q : Op Root g os L)
    (hSplit : trialsTrace plan fuel get = pre.map erase ++ .enter q.1 :: post.map erase)
    (hN : (trialsTrace plan fuel get).Nodup)
    (G : ExtraAt (spec hinit roots) pre.reverse q)
    (seed : Finset Edge) (U : Finset Nat) (hOrigin : Origin seed U G.before.state)
    (hInitial : ∀ x∈U,x∈G.before.state.known ∧ G.before.state.data.rank x=0) :
    ∃ (P Q : TrialSpine plan fuel get) (z : Address Root g os L → Nat),
      (P.addresses.getLast? = some q.1) ∧
      (∀ a ∈ addresses P Q, a ≠ q.1 → .enter a ∈ pre.map erase) ∧
      z q.1 = G.z ∧
      Set.InjOn z (↑(addresses P Q).toFinset : Set (Address Root g os L)) ∧
      (∀ a ∈ addresses P Q, BornOver a (z a)) ∧
      G.y ∈ U ∪ (addresses P Q).toFinset.image z ∧ (∀ a∈addresses P Q,z a∉U) ∧
      (∀ o∈(addresses P Q).toFinset.erase q.1,∃ h : 0<G.before.state.data.rank (z o),
        (G.before.owners.birth (z o) h).occ.1=o) := by
  have hEntry : .enter q.1 ∈ trialsTrace plan fuel get := by simp [hSplit]
  obtain ⟨P,hP⟩ := trial_spine_exists q.1 hEntry
  obtain ⟨Q,hQ,hOld⟩ := old_label_path_full hinit roots row hrow pre post q hSplit hN G
  have hPre (a : Address Root g os L) (hm : a ∈ addresses P Q) (hne : a ≠ q.1) :
      .enter a ∈ pre.map erase := by
    rcases List.mem_append.mp hm with hh | hh
    · exact selected_ancestors_before_last P.start P.path _ _ _
        (hSplit ▸ hN) (hSplit ▸ P.ordered) hP a hh hne
    · exact hQ a hh
  have hRoster (a : Address Root g os L) (ha : a ∈ (addresses P Q).toFinset) (hne : a ≠ q.1) :
      ∃ o : Op Root g os L, o.1 = a ∧ .enter o ∈ pre.reverse ∧ o ∈ words pre.reverse := by
    have hA := List.mem_toFinset.mp ha
    have he := hPre a hA hne
    have hp : pre.map erase <+: trialsTrace plan fuel get :=
      ⟨.enter q.1 :: post.map erase,hSplit.symm⟩
    have hOrder : [.read a,.enter a] <+ trialsTrace plan fuel get := by
      rcases List.mem_append.mp hA with h|h
      · exact P.prior_read h
      · exact Q.prior_read h
    have hRead := earlier_read_survives_prefix hN hp he hOrder
    obtain ⟨e,hm,hEq⟩ := List.mem_map.mp he
    cases e with
    | read o => simp [erase] at hEq
    | enter o =>
      have hh : o.1 = a := Event.enter.inj hEq
      have hRead' : .read o.1 ∈ pre.map erase := hh.symm ▸ hRead
      obtain ⟨b,hb,hbEq⟩ := List.mem_map.mp hRead'
      have hE : b = .read o := erase_injective (hbEq.trans (by rfl))
      exact ⟨o,hh,List.mem_reverse.mpr hm,words_of_read (List.mem_reverse.mpr (hE ▸ hb))⟩
  have hY : G.before.state.data.rank G.y = 0 ∨
      ∃ hi : 0 < G.before.state.data.rank G.y,
        (G.before.owners.birth G.y hi).occ.1 ∈ (addresses P Q).toFinset := by
    rcases hOld with h | ⟨hy,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨hy,List.mem_toFinset.mpr (List.mem_append_right _ h)⟩
  obtain ⟨z,hz,hZ,hBorn,hY'⟩ := actual_birth_labels_owned hinit _ G seed U hOrigin hInitial _ hRoster hY
  exact ⟨P,Q,z,hP,hPre,hz,hZ,(fun a ha => hBorn a (List.mem_toFinset.mpr ha)),hY'.1,(fun a ha=>hY'.2.1 a (List.mem_toFinset.mpr ha)),hY'.2.2⟩

theorem p3_extra_not_in_selected_faces
    (hi : ∀ T∈os,Eligible g T) (roots : Call Root g os L→Prop)
    (rev : List (Event (Op Root g os L))) (q : Op Root g os L)
    (G : ExtraAt (spec hi roots) rev q)
    (S : Finset (Address Root g os L)) (born : Address Root g os L→ℕ)
    (hOwn : ∀ o∈S.erase q.1,
      ∃ h : 0<G.before.state.data.rank (born o), (G.before.owners.birth (born o) h).occ.1=o) :
    edge G.z G.y∈g.toFinset ∧ G.z≠G.y ∧
      ∀ o∈S,¬(G.z∈faceVerts o.2.val ∧ G.y∈faceVerts o.2.val) := by
  classical
  have hzy : G.z≠G.y := fun h=>G.zNew (h.symm ▸ G.yOld)
  refine ⟨G.extra,hzy,?_⟩
  intro o ho hz
  by_cases hQ : o=q.1
  · subst o
    have h : faceVerts q.1.2.val={G.a,G.b,G.z} := G.vertices
    rw [h] at hz
    rcases Finset.mem_insert.mp hz.2 with hy|hy
    · exact G.ya hy
    · rcases Finset.mem_insert.mp hy with hy|hy
      · exact G.yb hy
      · exact hzy (Finset.mem_singleton.mp hy).symm
  · obtain ⟨hr,hK⟩:=hOwn o (Finset.mem_erase.mpr ⟨hQ,ho⟩)
    let B := G.before.owners.birth (born o) hr
    have h : faceVerts o.2.val={B.a,B.b,born o} := by
      have hB : faceVerts B.occ.1.2.val={B.a,B.b,born o} := B.vertices
      change B.occ.1=o at hK
      exact (congrArg (fun a=>faceVerts a.2.val) hK).symm.trans hB
    rw [h] at hz
    apply G.zNew
    rcases Finset.mem_insert.mp hz.1 with h1|h1
    · exact h1.symm ▸ B.aOld
    · rcases Finset.mem_insert.mp h1 with h1|h1
      · exact h1.symm ▸ B.bOld
      · exact (Finset.mem_singleton.mp h1).symm ▸ G.before.owners.rankKnown _ hr
end
end JSP960.TerminalDegreeAdaptive.ManySpines
