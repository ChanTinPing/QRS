module

public import CriticalQueryActualLateNativeStoppedPhysicalHole
public import CriticalQueryTrueResidualActualOriginalSampleAverage
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem positive_map_mass {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : FiniteLaw X) (f : X→Y) (x : X) (hx : 0<p.mass x) :
    0<(mapLaw p f).mass (f x) := by
  change 0<∑ y,if f y=f x then p.mass y else 0
  apply hx.trans_le
  have h := single_le_sum (f:=fun y=>if f y=f x then p.mass y else 0)
    (fun y _=>by split <;> simp [p.nonneg]) (mem_univ x)
  simpa only [ite_eq_left rfl] using! h

set_option maxHeartbeats 3500000 in
theorem native_stop_original_uniform_guard_once
    (G : SimpleGraph V) [DecidableRel G.Adj] (r W K N : ℕ) (hr : r≤(univ : Finset V).card)
    (hN : N≤r) (d : V) (hCap : ∀ x,(hostHits G x (univ : Finset V)).card≤W+2)
    (guard : (j : ℕ)→Path (IntegerAction W×OrderedArrival W V) j→Prop)
    (f : Finset V→ℝ) (hf : ∀ S,0≤f S) :
    let T := initCanonical univ r hr
    (∑ j∈range (N+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j ∧ guard j w then
        let F := orderedForwardCursor G W j T w
        pathMean (retainedSliceLaw F.state.unseen F.quota F.valid)
          (fun S=>f (F.state.processed∪S)) else 0))≤sliceMean univ r f := by
  classical
  dsimp only
  let T := initCanonical (univ : Finset V) r hr
  let F (j : ℕ) := orderedForwardCursor G W j T
  let Q := orderedSampleJoint G T W N
  let Z := Finset V×Path (IntegerAction W×OrderedArrival W V) N
  let cost (j : ℕ) (w : Path (IntegerAction W×OrderedArrival W V) j) (X : Finset V) : ℝ :=
    if guard j w then f ((F j w).state.processed∪X) else 0
  let g (j : ℕ) (z : Z) : ℝ :=
    if hj : j≤N then
      if firstLateEmpty K N (mapPath Prod.fst N z.2)=some j then
        cost j (takeTape N j hj z.2) (z.1∩(F j (takeTape N j hj z.2)).state.unseen)
      else 0
    else 0
  have hRewrite : (∑ j∈range (N+1),pathMean (orderedTrueTape G W j T)
      (fun w=>if firstLateEmpty K j (mapPath Prod.fst j w)=some j ∧ guard j w then
        pathMean (retainedSliceLaw (F j w).state.unseen (F j w).quota (F j w).valid)
          (fun S=>f ((F j w).state.processed∪S)) else 0))=
      ∑ j∈range (N+1),pathMean Q (g j) := by
    apply sum_congr rfl
    intro j hj
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    have ht := ordered_sample_first_late_empty_residual G T W K N j h hCap (cost j)
    change pathMean Q (fun z=>if firstLateEmpty K N (mapPath Prod.fst N z.2)=some j then
      cost j (takeTape N j h z.2) (z.1∩(F j (takeTape N j h z.2)).state.unseen) else 0)=_ at ht
    rw [show g j=(fun z=>if firstLateEmpty K N (mapPath Prod.fst N z.2)=some j then
      cost j (takeTape N j h z.2) (z.1∩(F j (takeTape N j h z.2)).state.unseen) else 0) by
        funext z; simp only [g,dite_eq_left h], ht]
    apply congrArg (pathMean (orderedTrueTape G W j T))
    funext w
    by_cases hE : firstLateEmpty K j (mapPath Prod.fst j w)=some j <;>
      by_cases hG : guard j w <;>
      simp [hE,hG,cost,pathMean,F]
  change _≤sliceMean univ r f
  rw [hRewrite,←pathMean_sliceLaw univ r hr]
  have hQF : pathMean Q (fun z=>f z.1)=pathMean (retainedSliceLaw univ r hr) f := by
    unfold Q orderedSampleJoint
    rw [pathMean_join_exact]
    have h (S : Finset V) :
        pathMean (orderedSampleTape G W S N T) (fun _=>f S)=f S := by
      unfold pathMean
      rw [←sum_mul,(orderedSampleTape G W S N T).total,one_mul]
    simp only [h]
    rfl
  rw [←hQF]
  have hSum : (∑ j∈range (N+1),pathMean Q (g j))=pathMean Q (fun z=>∑ j∈range (N+1),g j z) := by
    unfold pathMean
    simp only [mul_sum]
    exact sum_comm
  rw [hSum]
  unfold pathMean
  apply sum_le_sum
  rintro ⟨S,w⟩ _
  by_cases hPos : 0<Q.mass (S,w)
  · have hProd : 0<(retainedSliceLaw univ r hr).mass S*(orderedSampleTape G W S N T).mass w := hPos
    have hS : S∈(univ : Finset V).powersetCard r := by
      by_cases hs : S∈(univ : Finset V).powersetCard r
      · exact hs
      · exfalso
        have hz : (retainedSliceLaw univ r hr).mass S=0 := by unfold retainedSliceLaw; exact ite_eq_right hs
        rw [hz,zero_mul] at hProd
        exact (lt_irrefl 0 hProd)
    have hw := pos_of_mul_pos_right hProd ((retainedSliceLaw univ r hr).nonneg S)
    apply mul_le_mul_of_nonneg_left _ (Q.nonneg _)
    cases hE : firstLateEmpty K N (mapPath Prod.fst N w) with
    | none =>
      change (∑ j∈range (N+1),g j (S,w))≤f S
      simpa [g,hE] using hf S
    | some j =>
      have hj := (((first_late_empty_exact K N (mapPath Prod.fst N w)).2 j hE).1)
      have hjN : j≤N := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)
      let a := takeTape N j hjN w
      let : DecidableEq (Path (IntegerAction W×OrderedArrival W V) j) := Classical.decEq _
      have hwS : 0<(orderedSampleTape G W S j T).mass a := by
        rw [←ordered_take_sample_tape_law G W S T N j hjN]
        exact positive_map_mass _ _ w hw
      have hwT : 0<(orderedTrueTape G W j T).mass a := by
        let ff := fun z : Path (IntegerAction W×OrderedArrival W V) j=>if z=a then (1:ℝ) else 0
        have hAt := native_true_joint_tape_mean G T W j hCap ff
        change pathMean (orderedSampleJoint G T W j) (fun z=>ff z.2)=
          pathMean (orderedTrueTape G W j T) ff at hAt
        have hAtom := native_path_mean_atom (orderedTrueTape G W j T) a
        change pathMean (orderedTrueTape G W j T) ff=(orderedTrueTape G W j T).mass a at hAtom
        have he := hAt.trans hAtom
        rw [←he]
        have hSP : 0<(retainedSliceLaw univ r hr).mass S :=
          pos_of_mul_pos_left hProd ((orderedSampleTape G W S N T).nonneg w)
        refine (mul_pos hSP hwS).trans_le ?_
        unfold pathMean
        have h0 := single_le_sum (f:=fun z : Finset V×Path (IntegerAction W×OrderedArrival W V) j=>
            (orderedSampleJoint G T W j).mass z*ff z.2)
          (fun z _=>mul_nonneg ((orderedSampleJoint G T W j).nonneg z) (by unfold ff; split <;> norm_num))
          (mem_univ (S,a))
        simpa only [ff,ite_eq_left rfl,mul_one] using! h0
      have hStop := (ordinal_first_late_empty_on_fine_prefix K N j hjN w).mp hE
      have hEmpty := (native_actual_late_stop_is_closed_physical_hole G W r K j hr (hjN.trans hN) d hCap a hwT hStop).1
      have hUnion := ordered_sample_union_at_empty G univ S r W j hr hS hCap a hwS hEmpty
      change (∑ b∈range (N+1),g b (S,w))≤f S
      rw [sum_eq_single j]
      · simp only [g,dite_eq_left hjN,hE]
        change cost j a (S∩(F j a).state.unseen)≤f S
        unfold cost
        rw [hUnion]
        split
        · exact le_rfl
        · exact hf S
      · intro b hb hbj
        have h : b≤N := Nat.le_of_lt_succ (mem_range.mp hb)
        simp [g,h,hE,hbj.symm]
      · exact fun h=>(h (mem_range.mpr (Nat.lt_succ_of_le hjN))).elim
  · rw [le_antisymm (le_of_not_gt hPos) (Q.nonneg _),zero_mul,zero_mul]

#print axioms native_stop_original_uniform_guard_once
end
end JSP960.CriticalQuery.FixedSample
