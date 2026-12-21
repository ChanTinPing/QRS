module

public import CriticalQueryTrueResidualForestNativeCorePlantedLoss
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestSeedReachable (G : SimpleGraph V) (S K : Finset V) (z : V) : Prop :=
  ∃ x y : ↥S, x.val∈K ∧ y.val=z ∧ (G.induce (S : Set V)).Reachable x y

theorem TrueBFSRun.seed_reachability (G : SimpleGraph V) [DecidableRel G.Adj] (S K : Finset V)
    {T F : LiveState V} {ys : List (Observation V)} (h : TrueBFSRun G S T ys F)
    (hRestart : ∀ x,.restart x∉ys)
    (hInit : ∀ z∈T.processed ∪ oldActive T,forestSeedReachable G S K z) :
    (∀ z∈F.processed ∪ oldActive F,forestSeedReachable G S K z) ∧ F.roots=T.roots := by
  induction h with
  | nil => exact ⟨hInit,rfl⟩
  | cons T U F y ys hy hys ih =>
    have hRest (x : V) : .restart x∉ys := fun hx=>hRestart x (List.mem_cons_of_mem _ hx)
    cases hy with
    | restart x hq hx hd =>
      exact (hRestart x List.mem_cons_self).elim
    | pop x old ho born hn hb =>
      have hAct : x∈oldActive T := by simp [oldActive,active,ho]
      obtain ⟨root,p,hR,hP,hpath⟩ := hInit x (mem_union_right _ hAct)
      have hNew (z : V) (hz : z∈born.toFinset) : forestSeedReachable G S K z := by
        rw [hb] at hz
        have hzS := (mem_inter.mp hz).1
        have hzA : G.Adj x z := (mem_filter.mp (mem_inter.mp hz).2).2
        have hAdj : (G.induce (S : Set V)).Adj p ⟨z,hzS⟩ := by
          change G.Adj p.val z
          simpa only [hP] using hzA
        exact ⟨root,⟨z,hzS⟩,hR,rfl,hpath.trans hAdj.reachable⟩
      have hOld : oldActive (actualPop G T x born) ⊆ oldActive T ∪ born.toFinset := by
        intro z hz
        unfold oldActive actualPop at hz
        rw [fifo_exact_pop _ _ (by simp [ho]),List.toFinset_append] at hz
        exact mem_union.mpr ((mem_union.mp hz).imp (fun ht=>List.mem_toFinset.mpr
          (List.mem_of_mem_tail (List.mem_toFinset.mp ht))) id)
      apply ih hRest
      intro z hz
      rcases mem_union.mp hz with hz|hz
      · change z∈insert x T.processed at hz
        rcases mem_insert.mp hz with hz|hz
        · subst z
          exact ⟨root,p,hR,hP,hpath⟩
        · exact hInit z (mem_union_left _ hz)
      · rcases mem_union.mp (hOld hz) with hz|hz
        · exact hInit z (mem_union_right _ hz)
        · exact hNew z hz

theorem forest_seeded_fifo_reachability (G : SimpleGraph V) [DecidableRel G.Adj]
    (U S : Finset V) (seed : List V) (hSeed : seed.toFinset⊆S)
    {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (forestPlantedFIFOState U seed) ys F)
    (hNoRestart : ∀ x,.restart x∉ys) :
    (∀ z∈F.processed ∪ oldActive F,forestSeedReachable G S seed.toFinset z) ∧ F.roots=seed.toFinset := by
  apply h.seed_reachability G S seed.toFinset hNoRestart
  intro z hz
  have hZ : z∈seed.toFinset := by simpa [forestPlantedFIFOState,oldActive,active] using hz
  exact ⟨⟨z,hSeed hZ⟩,⟨z,hSeed hZ⟩,hZ,rfl,Reachable.rfl⟩

#print axioms forest_seeded_fifo_reachability
end
end JSP960.CriticalQuery.FixedSample
