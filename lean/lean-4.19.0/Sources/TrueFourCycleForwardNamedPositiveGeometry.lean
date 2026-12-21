module

public import TrueFourCycleForwardTwoRawPaid
public import TrueFourCycleForwardPositiveGeometry
@[expose] public section

/-! The extraction of kept scanner decisions on one fixed paid word
uses the actual chronology of its two accepting worlds. Only omitted
positions depend on the otherwise unrecorded repair forest. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem forward_pivot_seed_sparse (pivot : Offer) :
    ∀ U,(within U (faceEdges pivot)).card≤3*U.card := by
  intro U
  by_cases hU : U.card=0
  · obtain rfl := Finset.card_eq_zero.mp hU
    simp [within]
  have h := Finset.card_filter_le (faceEdges pivot) (fun e : Edge => e.1∈U ∧ e.2∈U)
  rw [faceEdges_card] at h
  exact h.trans (by omega)

set_option maxHeartbeats 1900000 in
theorem true_named_forward_omission_geometry
    {Root R : Type*} {g : Graph} {os : List Offer} {m B : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (pivot : Offer) (key : Fin m ↪ OfferType os) (hAway : ∀ i,(key i).val≠pivot)
    (caller : Fin m → Call Root g os B)
    (r : OfferType os×Bool → ℝ) (world : Fin m → Bool)
    (hOrder : StrictMono (fun i => r (key i,false)))
    (k : ℕ) (seen : Finset ℕ)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (hSeed : faceEdges pivot⊆within seen g.toFinset)
    (hCat : ∀ i,(caller i,key i)∈catalog (caller i))
    (hPrev : ∀ i : Fin m,∀ e∈(physicalCall (caller i)).focus,
      e∈faceEdges pivot ∨ ∃ j : Fin m,j < i ∧ e∈faceEdges (key j).val)
    (G : Finset Edge × Finset Edge) (raw : List R)
    (mark : R→SharedDeleteMark Edge) (ty : R→Offer)
    (hSame : ∀ p∈raw,(mark p).faces=faceEdges (ty p))
    (hActual : ∀ i : Fin m,∃ p∈activeTaggedDeleteTrace mark G raw,ty p=(key i).val) :
    let get (i : Fin m) := twoRawForwardGetter (B:=B) (g:=g) (Root:=Root) pivot r (world i)
    let block (i : Fin m) := (timed (get i) catalog nextCall k (nextCall (caller i,key i)) (r (key i,false))).1
    let P := actualPresentation Root g os B hinit
    let J := mixedForwardNamedJob key caller get
    ∃ skip : Finset (Fin m),
      skip.card≤38*(extraSnapshot P (faceEdges pivot) seen (forwardPaidCompilation P k (List.ofFn J))).card ∧
      (∀ i,i∉skip → ∀ c o,Action.invoke c o∈block i →
        o.2.val≠pivot ∧ ∀ j : Fin m,o.2.val≠(key j).val) ∧
      (∀ i,i∉skip → ∀ j,j∉skip → ∀ c o d p,Action.read c o∈block i → Action.read d p∈block j →
        o.2.val=p.2.val → i=j ∧ c=d ∧ o=p) := by
  classical
  intro get block P J
  let jobs := List.ofFn J
  let cast : Fin jobs.length ≃ Fin m := finCongr List.length_ofFn
  let blocks (i : Fin jobs.length) :=
    let U := jobs.get i
    (timed U.get P.catalog P.next k (P.next U.offer) (U.get U.offer)).1
  have hJob (i : Fin jobs.length) : jobs.get i=J (cast i) := List.get_ofFn J i
  have hMarkClock (i : Fin m) : get i (caller i,key i)=r (key i,false) :=
    twoRawForwardGetter_off_gate pivot r (world i) _ (hAway i)
  have hBlock (i : Fin jobs.length) : blocks i=block (cast i) := by
    unfold blocks
    rw [hJob]
    change (timed (get (cast i)) catalog nextCall k (nextCall (caller (cast i),key (cast i)))
      (get (cast i) (caller (cast i),key (cast i)))).1=_
    rw [hMarkClock]
  have hCommon : ∀ A∈jobs,∀ U∈jobs,∀ o,P.kind o=P.kind U.offer → A.get o=U.get U.offer := by
    intro A hA U hU o hE
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hU
    change o.2.val=(key j).val at hE
    change get i o=get j (caller j,key j)
    rw [show get i o=r (o.2,false) from twoRawForwardGetter_off_gate pivot r (world i) o
      (hE.symm ▸ hAway j),hMarkClock j,Subtype.ext hE]
  have hChron : jobs.Pairwise (fun A U => A.get A.offer < U.get U.offer) := by
    rw [List.pairwise_iff_get]
    intro i j h
    rw [hJob,hJob]
    change get (cast i) (caller (cast i),key (cast i)) < get (cast j) (caller (cast j),key (cast j))
    rw [hMarkClock,hMarkClock]
    exact hOrder h
  have hOld : ∀ i : Fin jobs.length,∀ e∈(P.data (jobs.get i).caller).focus,
      e∈faceEdges pivot ∨ ∃ j : Fin jobs.length,j < i ∧ e∈faceEdges (P.kind (jobs.get j).offer) := by
    intro i e he
    rw [hJob] at he
    rcases hPrev (cast i) e he with hs|⟨j,hj,ht⟩
    · exact Or.inl hs
    · refine Or.inr ⟨cast.symm j,hj,?_⟩
      rw [hJob,Equiv.apply_symm_apply]
      exact ht
  have hReady := forward_jobs_ready_from_earlier_face_support P seen (faceEdges pivot)
    (fun e he => (Finset.mem_filter.mp (hSeed he)).2) jobs
    (fun i => by rw [hJob]; exact hCat (cast i)) hOld
  have hOff : ∀ T∈os,enabled (faceEdges pivot) T=false → faceEdges T⊆faceEdges pivot := by
    intro T _ h
    simp [(single_pivot_seed_disables_only_itself pivot T).mp h]
  have hOn : ∀ A∈jobs,enabled (faceEdges pivot) (P.kind A.offer)=true := by
    intro A hA
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
    change enabled (faceEdges pivot) (key i).val=true
    cases h : enabled (faceEdges pivot) (key i).val with
    | true => rfl
    | false => exact (hAway i ((single_pivot_seed_disables_only_itself pivot (key i).val).mp h)).elim
  have hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  have hAct (i : Fin jobs.length) : ∃ p∈activeTaggedDeleteTrace mark G raw,ty p=P.kind (jobs.get i).offer := by
    rw [hJob]
    exact hActual (cast i)
  obtain ⟨skip,hSize,hRead,hInvoke,hOwn⟩ := true_bounded_extra_forward_paid_geometry P k jobs hHost
    hCanon seen (faceEdges pivot) hSeed hReady hOn hChron hCommon hOld hOff
    (canonical_catalog_type_injective hinit) 3 (forward_pivot_seed_sparse pivot) G raw mark ty hSame hAct
  let keepSkip := skip.map cast.toEmbedding
  have hMiss (i : Fin m) (hi : i∉keepSkip) : cast.symm i∉skip := fun h => hi
    (Finset.mem_map.mpr ⟨cast.symm i,h,Equiv.apply_symm_apply cast i⟩)
  have hB' (i : Fin m) : blocks (cast.symm i)=block i :=
    (hBlock (cast.symm i)).trans (congrArg block (Equiv.apply_symm_apply cast i))
  have hh := forward_paid_compilation_chronology P k seen jobs hReady
  have hSub (i : Fin jobs.length) : blocks i⊆forwardPaidCompilation P k jobs := fun a ha =>
    List.mem_flatMap.mpr ⟨jobs.get i,List.get_mem _ _,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩
  refine ⟨keepSkip,?_,?_,?_⟩
  · simpa [keepSkip] using hSize
  · intro i hi c o ho
    rw [←hB' i] at ho
    have hd := (timed_causal (jobs.get (cast.symm i)).get P.catalog P.next k
      (P.next (jobs.get (cast.symm i)).offer) ((jobs.get (cast.symm i)).get (jobs.get (cast.symm i)).offer)
      ({P.next (jobs.get (cast.symm i)).offer},∅) rfl)
    refine ⟨?_,?_⟩
    · intro he
      obtain ⟨xs,ys,hEq⟩ := List.append_of_mem ho
      have hLe : Action.read c o∈xs := (show Causal P.next
        ({P.next (jobs.get (cast.symm i)).offer},∅) (xs++Action.invoke c o::ys) from hEq ▸ hd).invoke_has_read
      have hR : Action.read c o∈blocks (cast.symm i) :=
        hEq.symm ▸ List.mem_append_left _ hLe
      have hEn := hRead (cast.symm i) (hMiss i hi) c o hR
      change enabled (faceEdges pivot) o.2.val=true at hEn
      rw [he,(single_pivot_seed_disables_only_itself pivot pivot).mpr rfl] at hEn
      exact Bool.false_ne_true hEn
    · intro j he
      apply hInvoke (cast.symm i) (hMiss i hi) (cast.symm j) c o ho
      rw [hJob,Equiv.apply_symm_apply]
      exact he
  · intro i hi j hj c o d p ho hp he
    rw [←hB' i] at ho
    rw [←hB' j] at hp
    have h1 := hh.read_focus_known_at_end P (hSub _ ho)
    have h2 := hh.read_focus_known_at_end P (hSub _ hp)
    obtain ⟨hIJ,rfl⟩ := hOwn (cast.symm i) (hMiss i hi) (cast.symm j) (hMiss j hj) c o d p ho hp he
    exact ⟨cast.symm.injective hIJ,(catalog_mem.mp h1.1).1.symm.trans (catalog_mem.mp h2.1).1,rfl⟩

end
end JSP960.TrueFourCycle
