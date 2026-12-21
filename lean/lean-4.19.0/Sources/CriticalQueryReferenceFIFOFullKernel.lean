module

public import CriticalQueryReferenceFIFOClosure
public import CriticalQueryReferenceFIFOTapeAdjacency
public import CriticalQueryReferenceVetoKernel
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem triangle_free_split_closed (R D : Finset V) (x : Finset V→Bool)
    (hx : ∀ v∈D,∀ u∈R\D,x {v,u}=false) :
    erTriangleFree R x ↔ erTriangleFree (R∩D) x ∧ erTriangleFree (R\D) x := by
  constructor
  · intro h
    exact ⟨fun t ht => h t (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp ht).1.trans inter_subset_left,(mem_powersetCard.mp ht).2⟩),
      fun t ht => h t (mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp ht).1.trans sdiff_subset,(mem_powersetCard.mp ht).2⟩)⟩
  · rintro ⟨hD,hU⟩ t ht hp
    have ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    by_cases hAll : t⊆D
    · exact hD t (mem_powersetCard.mpr ⟨subset_inter hsub hAll,hcard⟩) hp
    by_cases hDis : Disjoint t D
    · exact hU t (mem_powersetCard.mpr
        ⟨fun u hu => mem_sdiff.mpr ⟨hsub hu,fun huD => disjoint_left.mp hDis hu huD⟩,hcard⟩) hp
    have ⟨u,hu,huD⟩ := not_subset.mp hAll
    have ⟨v,hv,hvD⟩ := not_disjoint_iff.mp hDis
    have hne : v≠u := fun e => huD (e ▸ hvD)
    have he : {v,u}∈triangleMask t := mem_powersetCard.mpr
      ⟨insert_subset hv (singleton_subset_iff.mpr hu),by simp [hne]⟩
    have h := hp _ he
    rw [hx v hvD u (mem_sdiff.mpr ⟨hsub hu,huD⟩)] at h
    contradiction

/-- At an actual completed reference FIFO boundary, a fine tape that
can occur in triangle-free ER determines the discovered block.  On
that tape, conditioning on global triangle-freeness constrains precisely
the untouched induced block, which otherwise keeps its iid edges. -/
theorem reference_fifo_full_veto_kernel_at_empty
    (R : Finset V) (roots : List V) (cap n : ℕ) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (x : Finset V→Bool)
    (hpos : 0<eventProb (bitField (E:=Finset V) q hp hq)
      (fun y => (referenceFIFO R roots cap).readTrace y n refFIFOStart=
        (referenceFIFO R roots cap).readTrace x n refFIFOStart)) :
    let F := referenceFIFO R roots cap
    let t := F.run x n refFIFOStart
    let U := R\t.found
    let P := (univ : Finset (Finset V))\U.powersetCard 2
    let A (y : {e // e∉P}→Bool) := erTriangleFree U (inflateRemainder P y)
    let p := bitField (E:=Finset V) q hp hq
    let p₁ := bitField (E:={e // e∉P}) q hp hq
    let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart
    t.queue=[] → t.scan=none → erTriangleFree (R∩t.found) x →
    0<eventProb p₁ A →
    ∀ B : ({e // e∉P}→Bool)→Prop,
      eventProb p (fun y => Z y∧(erTriangleFree R y∧B (fun e => y e.val))) /
        eventProb p (fun y => Z y∧erTriangleFree R y) =
      eventProb p₁ (fun y => A y∧B y)/eventProb p₁ A := by
  dsimp only
  intro hQ hScan hTF hA B
  let F := referenceFIFO R roots cap
  let Z (y : Finset V→Bool) := F.readTrace y n refFIFOStart=F.readTrace x n refFIFOStart
  let W (y : Finset V→Bool) := erTriangleFree (R\(F.run y n refFIFOStart).found) y
  have hveto (y : Finset V→Bool) (hy : Z y) : erTriangleFree R y↔W y := by
    have hr := (F.trace_congr x y n refFIFOStart
      ((F.trace_fiber_iff x y n refFIFOStart).mp hy)).2
    have hc := referenceFIFO_no_cross_after_empty_queue R roots cap n y refFIFOStart
      refFIFO_start_inventory (refFIFO_start_edges R y)
    change erTriangleFree R y↔erTriangleFree (R\(F.run y n refFIFOStart).found) y
    rw [triangle_free_split_closed R _ y (hc (hr.symm ▸ hQ) (hr.symm ▸ hScan)),hr]
    have hFix := referenceFIFO_found_edges_determined_by_empty_tape R roots cap n x y hy.symm hQ hScan
    have htY : erTriangleFree (R∩(F.run x n refFIFOStart).found) y := by
      apply (erTriangleFree_congr_inside _ _ _ ?_).mp hTF
      intro e he
      obtain ⟨v,u,hne,hE⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
      have hv := (mem_powersetCard.mp he).1 (show v∈e by simp [hE])
      have hu := (mem_powersetCard.mp he).1 (show u∈e by simp [hE])
      rw [hE]
      exact hFix v (mem_inter.mp hv).2 u (mem_inter.mp hu).1 hne.symm
    exact and_iff_right htY
  have hNum (y : Finset V→Bool) : Z y∧(erTriangleFree R y∧ B (fun e => y e.val)) ↔ Z y∧(W y∧B (fun e => y e.val)) :=
    ⟨fun h => ⟨h.1,(hveto y h.1).mp h.2.1,h.2.2⟩,fun h => ⟨h.1,(hveto y h.1).mpr h.2.1,h.2.2⟩⟩
  have hDen (y : Finset V→Bool) : Z y∧erTriangleFree R y↔Z y∧W y :=
    ⟨fun h => ⟨h.1,(hveto y h.1).mp h.2⟩,fun h => ⟨h.1,(hveto y h.1).mpr h.2⟩⟩
  rw [show (fun y => Z y∧(erTriangleFree R y∧B (fun e => y e.val))) =
    (fun y => Z y∧(W y∧B (fun e => y e.val))) from funext (fun y => propext (hNum y)),
    show (fun y => Z y∧erTriangleFree R y)=(fun y => Z y∧W y) from funext (fun y => propext (hDen y))]
  exact er_veto_kernel_on_untouched_edges F (by intro; rfl) R q hp hq x n refFIFOStart hpos hA B

end
end JSP960.CriticalQuery.Reference
