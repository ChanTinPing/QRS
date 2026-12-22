module

public import TrueFourCycleMixedCleanProbability
public import TrueFourCycleThreePhysicalGateJobs
public import TrueFourCycleDirectAllOffCatalogue
public import BookPrivateCavityDisjointPairCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section

/-- True shared physical clock in all three queries. The clean
classification licenses only the first-read comparison; the model
factorization is between private occurrence experiments at (1,s,s). -/
theorem direct_three_clean_window
    {g : Graph} {os : List Offer} {L : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (k : ℕ) (hk : k≤L+1)
    (edgeAt : Fin 3→HostEdge g) (hEdge : Function.Injective edgeAt)
    (s D η : ℝ) (hs : s∈Icc (0:ℝ) 1) (hD : 0<D) (_hη : 0≤η)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hSeen : ∀ i,coversFocus seen ({(edgeAt i).val}:Finset Edge))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hOff : ∀ T∈os,¬faceVerts T⊆seen)
    (hCal : ∀ r : Fin 3,∀ e : HostEdge g,∀ t∈Icc (0:ℝ) 1,
      (callMass (rootCall (os:=os) (L:=L) r {e}) k t).toReal≤(1+η)*benchmark D t) :
    let root (j : Fin 3) := rootCall (os:=os) (L:=L) j {edgeAt j}
    let time (j : Fin 3) := if j=0 then 1 else s
    let clean : Set (OfferType os→ℝ) := {x |
      (∀ j : Fin 3,((callScan (root j) k (time j)).run (fun c=>x c.2)).2=true) ∧
      extraSnapshot (actualPresentation (Fin 3) g os L hinit) seed seen
        (mixedTrace (actualPresentation (Fin 3) g os L hinit) k
          (threePhysicalGateJobs (L:=L) x (edgeAt 0) (edgeAt 1) (edgeAt 2) s))=∅}
    ((PriorityClockLaw.clockMeasure clockMeasure) clean).toReal≤
      (1+η)^3*benchmark D 1*weight D s := by
  classical
  intro root time clean
  let O := Address (Fin 3) g os L
  let K := OfferType os
  have hEnabled := all_internal_off_enabled os seed seen
    (fun e he=>(Finset.mem_filter.mp (hSeed he)).2) hOff
  have hPriv (j : Fin 3) : MeasurableFibers (fun x : O→ℝ=>(callScan (root j) k (time j)).run x) :=
    scanner_measurable (fun (x : O→ℝ)=>x) (fun o=>measurable_pi_apply o)
      (fun o=>catalog (nextCall o)) k (fun _=>time j) measurable_const (catalog (root j))
  have hPhys (j : Fin 3) : MeasurableFibers (fun x : K→ℝ=>
      (callScan (root j) k (time j)).run (fun c=>x c.2)) :=
    scanner_measurable (fun (x : K→ℝ) (o : O)=>x o.2) (fun o=>measurable_pi_apply o.2)
      (fun o=>catalog (nextCall o)) k (fun _=>time j) measurable_const (catalog (root j))
  have hMeasure := actual_gate_clean_mass_at_most_private root k time clean hPriv hPhys (by
    intro x hx
    let jobs : Fin 3→MixedJob O (Call (Fin 3) g os L) ℝ :=
      fun j=>⟨x ∘ Prod.snd,root j,time j⟩
    let Js := threePhysicalGateJobs (L:=L) x (edgeAt 0) (edgeAt 1) (edgeAt 2) s
    have hJs : Js=(List.finRange 3).map jobs := by
      simp [Js,jobs,threePhysicalGateJobs,List.finRange_succ,root,time]
    have hMem (j : Fin 3) : jobs j∈Js := by rw [hJs]; exact List.mem_map_of_mem (by simp)
    have hTags := threePhysicalGateJobs_tags (L:=L) x (edgeAt 0) (edgeAt 1) (edgeAt 2) s
    have hRoot : Function.Injective (fun j=>(jobs j).root.root) := fun _ _ h=>h
    have hDep (J : MixedJob O (Call (Fin 3) g os L) ℝ) (hJ : J∈Js) :
        k+J.root.history.back.length≤L+1 := by
      rw [hJs] at hJ
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
      simpa [jobs,root,rootCall,History.empty] using hk
    have hCov (J : MixedJob O (Call (Fin 3) g os L) ℝ) (hJ : J∈Js) :
        coversFocus seen (physicalCall J.root).focus := by
      rw [hJs] at hJ
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
      simpa [jobs,root,rootCall,physicalCall,physicalFocus] using hSeen j
    have hDis (J : MixedJob O (Call (Fin 3) g os L) ℝ) (hJ : J∈Js)
        (Q : MixedJob O (Call (Fin 3) g os L) ℝ) (hQ : Q∈Js) (hne : J.root≠Q.root) :
        Disjoint (physicalCall J.root).focus (physicalCall Q.root).focus := by
      rw [hJs] at hJ hQ
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hJ
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hQ
      have hjq : j≠q := fun h=>hne (h ▸ rfl)
      have hEq : (edgeAt j).val≠(edgeAt q).val :=
        fun h=>hjq (hEdge (Subtype.ext h))
      simpa [jobs,root,rootCall,physicalCall,physicalFocus] using
        (Finset.disjoint_singleton.mpr hEq)
    have ⟨hNd,hCross⟩ := mixed_clean_private_read_words hinit k jobs Js
      hMem hRoot hTags hDep seed seen hCanon hSeed hEnabled hCov hDis hx.2
    exact ⟨hx.1,hNd,hCross⟩)
  have hFin : (∏ j,callMass (root j) k (time j))≠⊤ :=
    ENNReal.prod_ne_top (fun _ _=>measure_ne_top _ _)
  have hP := ENNReal.toReal_mono hFin hMeasure
  rw [ENNReal.toReal_prod] at hP
  apply hP.trans
  have hCal' j : (callMass (root j) k (time j)).toReal≤(1+η)*benchmark D (time j) := by
    apply hCal
    by_cases h : j=0 <;> simp [time,h,hs]
  refine (Finset.prod_le_prod₀ (fun _ _=>ENNReal.toReal_nonneg) (fun j _=>hCal' j)).trans_eq ?_
  rw [Fin.prod_univ_three]
  simp only [time,ite_eq_left rfl,show (1:Fin 3)≠0 by decide,show (2:Fin 3)≠0 by decide,ite_false]
  rw [weight, ← benchmark_sq hD.le hs.1]
  ring

end
end JSP960.TrueFourCycle
