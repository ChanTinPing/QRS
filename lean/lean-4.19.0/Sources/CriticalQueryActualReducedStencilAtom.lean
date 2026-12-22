module

public import CriticalQueryReducedStencilSources
public import Mathlib.Topology.Algebra.Monoid
@[expose] public section

/-! The reduced source description gives the exact (zero weights included)
pointwise product upper bound on assigned retained vertices in the
actual frozen ordered host replay. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Filter Topology
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem le_product_of_all_positive_paddings
    (a : ℝ) (w : I→ℝ) (h : ∀ ε : ℝ,0<ε→a≤∏ i,(w i+ε)) :
    a≤∏ i,w i := by
  have hc : Continuous (fun ε : ℝ=>∏ i,(w i+ε)) :=
    continuous_finsetProd (f:=fun i (ε : ℝ)=>w i+ε) (univ : Finset I)
      (fun i _=>show Continuous (fun ε : ℝ=>w i+(id ε)) from continuous_const.add continuous_id)
  have h0 : ContinuousWithinAt (fun ε : ℝ=>∏ i,(w i+ε)) (Set.Ioi (0:ℝ)) 0 := hc.continuousWithinAt
  have hlim : Tendsto (fun ε : ℝ=>∏ i,(w i+ε)) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 (∏ i,w i)) := by
    simpa only [ContinuousWithinAt,add_zero] using h0
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with e he
  exact h e he

theorem actual_reduced_stencil_atom_upper
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ x,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G x).card)
    (pos : I→ℕ) (F : AbstractOrdinalFIFO) (hF : F=ordinalFromCounts (finalHistory n (h.map Prod.fst) a))
    (Src : ∀ i,ReducedStencilSource F pos i)
    (hMix : ∀ i,match Src i with
      | .mixed s _ _ => (FixedRawHostWindow.ω G Wh)^s*(2*(Fintype.card V:ℝ))≤1
      | _ => True)
    (hUnique : ∀ i j k,(Src i).touches k→(Src j).touches k→i=j)
    (hWaiting : ∀ i,(chronologicalOrderedBirths h).length≤
      match Src i with
      | .root _ => pos i
      | .short j _ _ => pos j
      | .mixed _ path _ => path.vertex 0)
    (hEnd : ∀ i,pos i<F.known)
    (val : I→V) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    probability Q (fun z=>∀ i,(labels z).getD (pos i) d=val i)≤
      ∏ i,(Src i).weight (ordinaryNeighborLaw G Wh.nonemptyRow) val := by
  classical
  subst F
  let F := ordinalFromCounts (finalHistory n (h.map Prod.fst) a)
  let P := ordinaryNeighborLaw G Wh.nonemptyRow
  let Q := orderedFixedReferenceCounts G T W n h a
  let labels := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
  have hSize (u : Path (OrderedArrival W V) n) (hu : 0<Q.mass u) :
      (labels u).length=F.known := by
    have R := good_fixed_counts_certify_every_physical_atom G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0
      Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun x=>Nat.cast_nonneg _) Wh.hostSize n h a u hL hLen hAct hu
    have hB := R.2.aligned.1
    rw [finalHistory_zipped_counts] at hB
    exact hB.symm
  apply le_product_of_all_positive_paddings
  intro ε hε
  let C := fun i=>(Src i).factor P val ε
  have hv (i : I) : LiteralConnectorGood P (C i) := by
    have hm := hMix i
    dsimp only [C]
    cases H : Src i with
    | root p => exact literal_root_factor_ok P F (pos i) (val i) p
    | mixed s road p => exact literal_mixed_suffix_factor_ok G Wh road (val i) (by simpa only [H] using hm)
    | short j hj he => exact literal_pinned_edge_factor_ok P F (pos i) (pos j) hj he (val j) (val i) ε hε
  have hw (i) : (chronologicalOrderedBirths h).length≤(C i).anchor := by
    have H := hWaiting i
    dsimp only [C]
    cases Hs : Src i <;> simpa only [Hs] using! H
  have hTouch : ∀ i j k,(C i).touches k→(C j).touches k→i=j := by
    intro i j k hi hj
    exact hUnique i j k ((reduced_source_factor_touches (Src i) P val ε k).mp hi)
      ((reduced_source_factor_touches (Src j) P val ε k).mp hj)
  have hProb := literal_stencil_test_supported_count_script G Wh T W d h n a hL hLen hAct
    hHalfRoot hHalfChild C hv hTouch hw
  have hCompare : probability Q (fun u=>∀ i,(labels u).getD (pos i) d=val i)≤
      probability Q (fun u=>∀ i,(C i).register d (labels u)=.active 0 (C i).target) := by
    unfold probability
    apply sum_le_sum
    intro u _
    by_cases hu : 0<Q.mass u
    · by_cases hit : ∀ i,(labels u).getD (pos i) d=val i
      · have hW (i : I) : (C i).register d (labels u)=.active 0 (C i).target := by
          have hLast := reduced_source_factor_last (Src i) P val ε
          change (C i).chain.vertex (Fin.last (C i).steps)=pos i at hLast
          have hTip : (C i).chain.vertex (Fin.last (C i).steps)<(labels u).length := by
            rw [hLast,hSize u hu]
            exact hEnd i
          rw [literal_connector_terminal_register (C i) d (labels u) hTip
            (reduced_source_factor_allowed_at_assignment (Src i) P val ε d (labels u) hit),
            hLast,hit i]
          dsimp only [C]
          cases Src i <;> rfl
        rw [ite_eq_left hit,ite_eq_left hW]
      · simp only [ite_eq_right hit]
        split
        · exact Q.nonneg _
        · exact le_rfl
    · simp only [le_antisymm (not_lt.mp hu) (Q.nonneg u),ite_self,le_refl]
  apply (hCompare.trans hProb).trans
  refine prod_le_prod₀ (s:=univ) (f:=fun i=>(C i).cost)
    (g:=fun i=>(Src i).weight P val+ε) ?_ ?_
  · intro i _
    exact (hv i).positive.le
  · intro i _
    exact reduced_source_factor_cost_le_add_err (Src i) P val ε hε.le

#print axioms actual_reduced_stencil_atom_upper
end
end JSP960.CriticalQuery.FixedSample
