module

public import CriticalQuerySeededReferenceGeometry
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1000000 in
theorem seeded_reference_scanned_positive (R : Finset V) (x : Finset V→Bool)
    (v : V) (todo : List V) (D Z : Finset V) (Q : List V)
    (hD : D⊆R) (hv : v∈D) (hSub : ∀ u∈todo,u∈R) (hNd : todo.Nodup)
    (e : Finset V) :
    (e,true)∈(seededReferenceFIFO R).readTrace x todo.length ⟨D,Q,some (v,todo),Z⟩ ↔
      ∃ u∈todo,u∉D ∧ x {v,u}=true ∧ e={v,u} := by
  induction todo generalizing D Q with
  | nil => simp [AnchoredExposure.readTrace]
  | cons u todo ih =>
    let s : RefFIFOState V := ⟨D,Q,some (v,u::todo),Z⟩
    let F := seededReferenceFIFO R
    have hCap : ¬R.card+1≤D.card := by have := card_le_card hD; omega
    have hu : u∈R := hSub u (by simp)
    have hSub' (j : V) (hj : j∈todo) := hSub j (by simp [hj])
    have hNd' := List.nodup_cons.mp hNd
    have hFresh (j : V) (hj : j∈todo) : j≠u := fun he=>hNd'.1 (he ▸ hj)
    by_cases huD : u∈D
    · have hQ : F.query s=none := by simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,refBirthOnlyQuery,s,hCap,huD]
      have hNext : F.next x s=⟨D,Q,some (v,todo),Z⟩ := by
        simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,AnchoredExposure.next,refBirthOnlyQuery,s,refFIFOUpdate,hCap,huD]
      change (e,true)∈F.readTrace x (todo.length+1) s↔_
      simp only [AnchoredExposure.readTrace,hQ,Option.elim,hNext]
      rw [ih D Q hD hv hSub' hNd'.2]
      constructor
      · rintro ⟨j,hj,ha,hb,hc⟩
        exact ⟨j,List.mem_cons_of_mem _ hj,ha,hb,hc⟩
      · rintro ⟨j,hj,ha,hb,hc⟩
        rcases List.mem_cons.mp hj with rfl|hj
        · exact (ha huD).elim
        · exact ⟨j,hj,ha,hb,hc⟩
    · have hQ : F.query s=some {v,u} := by
        simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,refBirthOnlyQuery,s,hCap,huD,hv]
      by_cases hb : x {v,u}=true
      · have hNext : F.next x s=⟨insert u D,Q++[u],some (v,todo),Z⟩ := by
          simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,AnchoredExposure.next,refBirthOnlyQuery,s,
            refFIFOUpdate,hCap,huD,hv,hb]
        change (e,true)∈F.readTrace x (todo.length+1) s↔_
        simp only [AnchoredExposure.readTrace,hQ,Option.elim,hNext,List.mem_cons,hb,Prod.mk.injEq,and_true]
        rw [ih (insert u D) (Q++[u]) (insert_subset hu hD) (mem_insert_of_mem hv) hSub' hNd'.2]
        constructor
        · rintro (he|⟨j,hj,ha,hb',hc⟩)
          · exact ⟨u,by simp,huD,hb,he⟩
          · exact ⟨j,Or.inr hj,fun a=>ha (mem_insert_of_mem a),hb',hc⟩
        · rintro ⟨j,hj,ha,hb',hc⟩
          rcases hj with rfl|hj
          · exact Or.inl hc
          · exact Or.inr ⟨j,hj,fun h=>((mem_insert.mp h).elim (hFresh j hj) ha),hb',hc⟩
      · have hNext : F.next x s=⟨D,Q,some (v,todo),Z⟩ := by
          simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,AnchoredExposure.next,refBirthOnlyQuery,s,
            refFIFOUpdate,hCap,huD,hv,hb]
        change (e,true)∈F.readTrace x (todo.length+1) s↔_
        simp only [AnchoredExposure.readTrace,hQ,Option.elim,hNext,List.mem_cons,Prod.mk.injEq,
          show x {v,u}=false by cases h:x {v,u} <;> simp_all,Bool.true_eq_false,and_false,false_or]
        rw [ih D Q hD hv hSub' hNd'.2]
        constructor
        · rintro ⟨j,hj,ha,hb',hc⟩
          exact ⟨j,Or.inr hj,ha,hb',hc⟩
        · rintro ⟨j,hj,ha,hb',hc⟩
          rcases hj with rfl|hj
          · exact (hb hb').elim
          · exact ⟨j,hj,ha,hb',hc⟩

theorem seeded_reference_whole_row_positive (R : Finset V) (x : Finset V→Bool)
    (s : RefFIFOState V) (h : RefFIFOBatchClean R s) (v : V) (Q : List V)
    (hQ : s.queue=v::Q) (e : Finset V) :
    (e,true)∈(seededReferenceFIFO R).readTrace x (R.card+1) s ↔
      ∃ u∈R\s.found,x {v,u}=true ∧ e={v,u} := by
  let F := seededReferenceFIFO R
  let L := (R.erase v).toList
  have hv : v∈s.found := by rw [h.all,hQ]; simp
  have hV := h.found hv
  have hC : ¬R.card+1≤s.found.card := by have := card_le_card h.found; omega
  have hLen : R.card+1=1+L.length+1 := by
    rw [show L.length=(R.erase v).card by simp [L],card_erase_of_mem hV]
    have hp := card_pos.mpr ⟨v,hV⟩
    omega
  have hQ0 : F.query s=none := by
    simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,refBirthOnlyQuery,hC,h.scan]
  have hNext : F.next x s=⟨s.found,Q,some (v,L),s.processed⟩ := by
    simp [F,seededReferenceFIFO,referenceBirthOnlyFIFO,AnchoredExposure.next,refBirthOnlyQuery,
      refFIFOUpdate,hC,h.scan,hQ,L]
  have hLast : (F.run x L.length (F.next x s)).scan=some (v,[]) := by
    rw [hNext]
    unfold F seededReferenceFIFO
    rw [reference_birth_run_eq]
    have hRun := reference_fifo_fullscan_exact R [] (R.card+1) (Nat.lt_succ_self _) x
      s.found s.processed Q v L h.found hv
      (fun j hj=>(mem_erase.mp (mem_toList.mp hj)).2) (R.erase v).nodup_toList
    dsimp only at hRun
    rw [hRun]
  have hEnd : F.query (F.run x L.length (F.next x s))=none := by
    change refBirthOnlyQuery (R.card+1) (F.run x L.length (F.next x s))=none
    unfold refBirthOnlyQuery
    split <;> simp [hLast]
  change (e,true)∈F.readTrace x (R.card+1) s↔_
  rw [hLen,show 1+L.length+1=Nat.succ (L.length+1) by omega,AnchoredExposure.readTrace,hQ0]
  simp only [Option.elim]
  rw [reference_trace_append_runs F x (F.next x s) L.length 1,show F.readTrace x 1 (F.run x L.length (F.next x s))=[] by
    simp [AnchoredExposure.readTrace,hEnd],List.append_nil,hNext]
  rw [seeded_reference_scanned_positive R x v L s.found s.processed Q h.found hv
    (fun j hj=>(mem_erase.mp (mem_toList.mp hj)).2) (R.erase v).nodup_toList e]
  constructor
  · rintro ⟨u,hu,hD,hb,he⟩
    exact ⟨u,mem_sdiff.mpr ⟨(mem_erase.mp (mem_toList.mp hu)).2,hD⟩,hb,he⟩
  · rintro ⟨u,hu,hb,he⟩
    obtain ⟨hu,hD⟩ := mem_sdiff.mp hu
    exact ⟨u,mem_toList.mpr (mem_erase.mpr ⟨fun h=>hD (h.symm ▸ hv),hu⟩),hD,hb,he⟩

#print axioms seeded_reference_whole_row_positive
end
end JSP960.CriticalQuery.FixedSample
