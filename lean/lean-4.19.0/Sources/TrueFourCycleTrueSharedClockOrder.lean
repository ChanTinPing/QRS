module

public import TrueFourCycleActualSuffixVariance
public import TrueFourCycleSharedDeleteCascade
public import RemovalTerminalLawEarlyTracking
public import BookJointSurvivalGeometry
@[expose] public section

/-! Compile a one-clock replacement into a single chronological
schedule on the actual candidate indices. Every nonpivot candidate
is enabled in both worlds and the pivot has exactly two occurrences,
each enabled in its own world alone. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open MeasureTheory
open scoped BigOperators
noncomputable section

def twoClockRoster {d : ℕ} (i : Fin d) : List (Fin d × Bool) :=
  (i,true) :: (List.finRange d).map (fun j => (j,false))

def twoClockOrder {d : ℕ} (i : Fin d) (x : RawTwoTape d) : List (Fin d × Bool) :=
  (twoClockRoster i).mergeSort (fun u v => decide (x u≤x v))

def leftPriorityFlag {d : ℕ} (q : Fin d × Bool) : Bool := !q.2

def rightPriorityFlag {d : ℕ} (i : Fin d) (q : Fin d × Bool) : Bool :=
  q.2 || decide (q.1≠i)

def twoClockChoose {d : ℕ} (i j : Fin d) : Fin d × Bool :=
  (j,decide (j=i))

@[simp]
theorem mem_twoClockRoster {d : ℕ} (i : Fin d) (q : Fin d × Bool) :
    q∈twoClockRoster i ↔ q.2=false ∨ q=(i,true) := by
  obtain ⟨j,b⟩ := q
  cases b <;> simp [twoClockRoster]

theorem twoClockRoster_nodup {d : ℕ} (i : Fin d) : (twoClockRoster i).Nodup := by
  unfold twoClockRoster
  apply List.nodup_cons.mpr
  refine ⟨by simp, List.Nodup.map ?_ (List.nodup_finRange d)⟩
  intro j k h
  exact congrArg Prod.fst h

theorem twoClockOrder_right_flags_exact {d : ℕ} (i : Fin d) (q : Fin d × Bool)
    (hq : q∈twoClockRoster i) :
    rightPriorityFlag i q = true ↔ q=twoClockChoose i q.1 := by
  obtain ⟨j,b⟩ := q
  by_cases h : j=i <;> cases b <;> simp [twoClockChoose,rightPriorityFlag,h] at hq ⊢

theorem twoClock_flags_disagree_exact {d : ℕ} (i : Fin d) (q : Fin d × Bool)
    (hq : q∈twoClockRoster i) :
    leftPriorityFlag q ≠ rightPriorityFlag i q ↔ q.1=i := by
  obtain ⟨j,b⟩ := q
  by_cases h : j=i <;> cases b <;> simp [leftPriorityFlag,rightPriorityFlag,h] at hq ⊢

theorem swap_clock_eq_selected {d : ℕ} (i j : Fin d) (x : RawTwoTape d) :
    hybrid (pointSwap i x) d j=x (twoClockChoose i j) := by
  simp only [hybrid,ite_eq_left j.isLt,pointSwap_apply,twoClockChoose]
  by_cases hj : j=i
  · subst j
    simp [pointSwapIndex]
  · simp only [decide_eq_false_iff_not.mpr hj,pointSwapIndex]
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne
      (fun h => hj (congrArg Prod.fst h)) (fun h => hj (congrArg Prod.fst h)))

private theorem c4_strict_sort_of_nodup {O : Type*} (L : List O) (f : O → ℝ)
    (hN : L.Nodup) (hF : Function.Injective f) :
    (L.mergeSort (fun u v => decide (f u ≤ f v))).Pairwise (fun u v => f u < f v) := by
  have hle : (L.mergeSort (fun u v => decide (f u ≤ f v))).Pairwise (fun u v => f u ≤ f v) := by
    simpa only [decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := fun u v => decide (f u ≤ f v))
        (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
        (fun a b => by simp [le_total]) L)
  have hn := (List.mergeSort_perm L (fun u v => decide (f u ≤ f v))).symm.nodup hN
  change (L.mergeSort _).Pairwise (· ≠ ·) at hn
  rw [List.pairwise_iff_getElem] at hle hn ⊢
  exact fun i j hi hj hij => lt_of_le_of_ne (hle i j hi hj hij)
    (fun hh => hn i j hi hj hij (hF hh))

private theorem c4_sorted_perm_unique {O : Type*} (f : O → ℝ) {L R : List O}
    (hP : L.Perm R) (hL : L.Pairwise (fun u v => f u<f v))
    (hR : R.Pairwise (fun u v => f u<f v)) : L=R := by
  let r (u v : O) := f u<f v ∨ u=v
  let : Std.Antisymm r := ⟨by
    intro u v huv hvu
    rcases huv with h|h
    · rcases hvu with h'|h'
      · exact (lt_asymm h h').elim
      · exact h'.symm
    · exact h⟩
  exact hP.eq_of_pairwise' (r:=r) (hL.imp Or.inl) (hR.imp Or.inl)

private theorem twoClock_order_extract
    {d : ℕ} (i : Fin d) (x : RawTwoTape d) (hx : Function.Injective x)
    (f : Fin d → Fin d × Bool) (hfst : ∀ j,(f j).1=j)
    (keep : Fin d × Bool → Bool)
    (hSelect : ∀ q, q∈twoClockRoster i → (keep q=true ↔ q=f q.1))
    (hMem : ∀ j,f j∈twoClockRoster i) :
    ((twoClockOrder i x).filter keep).map Prod.fst =
      (List.finRange d).mergeSort (fun u v => decide (x (f u)≤x (f v))) := by
  let A := (twoClockOrder i x).filter keep
  let B := (List.finRange d).mergeSort (fun u v => decide (x (f u)≤x (f v)))
  have hRoster : ∀ q,q∈twoClockOrder i x ↔ q∈twoClockRoster i :=
    fun q => (List.mergeSort_perm _ _).mem_iff
  have ha (q : Fin d × Bool) (hq : q∈A) : q=f q.1 := by
    have hm := List.mem_filter.mp hq
    exact (hSelect q ((hRoster q).mp hm.1)).mp hm.2
  have hN0 : (twoClockOrder i x).Nodup :=
    (List.mergeSort_perm _ _).symm.nodup (twoClockRoster_nodup i)
  have hN : (A.map Prod.fst).Nodup := by
    apply (List.nodup_map_iff_inj_on (hN0.filter keep)).mpr
    intro q hq r hr he
    exact (ha q hq).trans ((congrArg f he).trans (ha r hr).symm)
  have hP : (A.map Prod.fst).Perm B := by
    apply (List.perm_ext_iff_of_nodup hN
      ((List.mergeSort_perm _ _).symm.nodup (List.nodup_finRange d))).mpr
    intro j
    have h1 : j∈B := by
      dsimp [B]
      rw [(List.mergeSort_perm _ _).mem_iff]
      simp
    have h2 : f j∈A := by
      exact List.mem_filter.mpr ⟨(hRoster _).mpr (hMem j),
        (hSelect (f j) (hMem j)).mpr (by rw [hfst j])⟩
    have h3 : j∈A.map Prod.fst := by
      rw [←hfst j]
      exact List.mem_map_of_mem h2
    exact ⟨fun _ => h1,fun _ => h3⟩
  apply c4_sorted_perm_unique (x ∘ f) hP
  · rw [List.pairwise_map]
    apply ((c4_strict_sort_of_nodup (twoClockRoster i) x (twoClockRoster_nodup i) hx).filter keep).imp_of_mem
    intro q r hq hr he
    change x (f q.1)<x (f r.1)
    rwa [←ha q hq,←ha r hr]
  · exact c4_strict_sort_of_nodup _ _ (List.nodup_finRange d) (hx.comp
      (fun u v h => by simpa only [hfst] using congrArg Prod.fst h))

theorem actual_sorted_left_is_shared_schedule {d : ℕ} (i : Fin d) (x : RawTwoTape d)
    (hx : Function.Injective x) (label : Fin d → Offer) :
    (((twoClockOrder i x).filter leftPriorityFlag).map (fun q => label q.1)) =
      c4PhaseOrder label (hybrid x d) := by
  have he := twoClock_order_extract i x hx (fun j => (j,false)) (fun _ => rfl)
    leftPriorityFlag (fun q _ => by rcases q with ⟨j,b⟩; cases b <;> simp [leftPriorityFlag])
    (fun j => (mem_twoClockRoster i _).mpr (Or.inl rfl))
  change List.map (label ∘ Prod.fst) _ = _
  rw [←List.map_map,he]
  simp [c4PhaseOrder,hybrid]

theorem actual_sorted_right_is_shared_schedule {d : ℕ} (i : Fin d) (x : RawTwoTape d)
    (hx : Function.Injective x) (label : Fin d → Offer) :
    (((twoClockOrder i x).filter (rightPriorityFlag i)).map (fun q => label q.1)) =
      c4PhaseOrder label (hybrid (pointSwap i x) d) := by
  have hMem (j : Fin d) : twoClockChoose i j∈twoClockRoster i := by
    by_cases h : j=i <;> simp [twoClockChoose,h]
  change List.map (label ∘ Prod.fst) _ = _
  rw [←List.map_map,twoClock_order_extract i x hx (twoClockChoose i) (fun _ => rfl)
    (rightPriorityFlag i) (twoClockOrder_right_flags_exact i) hMem]
  simp only [c4PhaseOrder,swap_clock_eq_selected]

open JSP960.BookJointSurvival JSP960.RemovalTerminalLaw

def trueFlaggedMark {d : ℕ} (label : Fin d → Offer) (i : Fin d) (q : Fin d × Bool) :
    SharedDeleteMark Edge :=
  ⟨offerEdges (label q.1),leftPriorityFlag q,rightPriorityFlag i q⟩

def trueResampleSchedule {d : ℕ} (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) :
    List (SharedDeleteMark Edge) :=
  (twoClockOrder i x).map (trueFlaggedMark label i)

def flaggedSingleDelete (g : Finset Edge) (T : Offer) (flag : Bool) : Finset Edge :=
  if flag && decide (offerEdges T ⊆ g) then g\offerEdges T else g

theorem finite_flagged_scan_projection {Q : Type*} (label : Q → Offer) (flag : Q → Bool)
    (xs : List Q) (g : Graph) (hg : g.Nodup) :
    xs.foldl (fun P q => flaggedSingleDelete P (label q) (flag q)) g.toFinset =
      (scan g ((xs.filter flag).map label)).1.toFinset := by
  induction xs generalizing g with
  | nil => rfl
  | cons q qs ih =>
    cases hF : flag q
    · simpa only [List.foldl_cons,flaggedSingleDelete,hF,Bool.false_and,
        Bool.false_eq_true,ite_false,List.filter_cons] using ih g hg
    · simp only [List.foldl_cons,List.filter_cons,hF,ite_true,List.map_cons]
      have hTest : offerEdges (label q) ⊆ g.toFinset ↔ Eligible g (label q) := by
        rw [eligible_iff_edges]
        simp only [Finset.subset_iff,mem_offerEdges,List.mem_toFinset]
      by_cases hT : Eligible g (label q)
      · have hErase : (removeOffer g (label q)).toFinset=g.toFinset\offerEdges (label q) := by
          ext e
          simp only [List.mem_toFinset,removed_edge_mem_iff g hg,Finset.mem_sdiff,mem_offerEdges]
        have hUpdate : flaggedSingleDelete g.toFinset (label q) true =
            (removeOffer g (label q)).toFinset := by
          rw [hErase]
          simp [flaggedSingleDelete,hTest,hT]
        rw [hUpdate]
        simpa [scan,hT] using ih _ (remove_nodup hg (label q))
      · have hUpdate : flaggedSingleDelete g.toFinset (label q) true = g.toFinset := by
          simp [flaggedSingleDelete,hTest,hT]
        rw [hUpdate]
        simpa [scan,hT] using ih _ hg

theorem true_shared_clock_schedule_projection {d : ℕ}
    (g : Graph) (hg : g.Nodup) (label : Fin d → Offer) (i : Fin d)
    (x : RawTwoTape d) (hx : Function.Injective x) :
    ((trueResampleSchedule label i x).foldl commonDeleteStep (g.toFinset,g.toFinset)) =
      ((scan g (c4PhaseOrder label (hybrid x d))).1.toFinset,
       (scan g (c4PhaseOrder label (hybrid (pointSwap i x) d))).1.toFinset) := by
  let L := twoClockOrder i x
  have hp (A : Finset Edge × Finset Edge) :
      (L.map (trueFlaggedMark label i)).foldl commonDeleteStep A =
      (L.foldl (fun P q => flaggedSingleDelete P (label q.1) (leftPriorityFlag q)) A.1,
       L.foldl (fun P q => flaggedSingleDelete P (label q.1) (rightPriorityFlag i q)) A.2) := by
    induction L generalizing A with
    | nil => cases A; rfl
    | cons q qs ih =>
      rw [List.map_cons,List.foldl_cons,ih]
      rfl
  rw [trueResampleSchedule,hp]
  rw [finite_flagged_scan_projection (fun (q : Fin d × Bool) => label q.1) leftPriorityFlag L g hg,
     finite_flagged_scan_projection (fun (q : Fin d × Bool) => label q.1) (rightPriorityFlag i) L g hg]
  rw [show L=twoClockOrder i x from rfl,actual_sorted_left_is_shared_schedule i x hx label,
    actual_sorted_right_is_shared_schedule i x hx label]

theorem true_shared_clock_active_trace_physical_bound {d : ℕ}
    (g : Graph) (hg : g.Nodup) (label : Fin d → Offer) (i : Fin d)
    (x : RawTwoTape d) (hx : Function.Injective x) :
    let A := (scan g (c4PhaseOrder label (hybrid x d))).1.toFinset
    let B := (scan g (c4PhaseOrder label (hybrid (pointSwap i x) d))).1.toFinset
    ((A\B)∪(B\A)).card ≤ 3*(actualActiveDeleteTrace (g.toFinset,g.toFinset)
      (trueResampleSchedule label i x)).length := by
  intro A B
  have hc := true_discrepant_schedule_card_bound (g.toFinset) (trueResampleSchedule label i x) 3
    (fun T hT => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hT
      exact (card_offerEdges (label q.1)).le)
  rw [true_shared_clock_schedule_projection g hg label i x hx] at hc
  exact hc


def rawPhysicalFinEdge (n : ℕ) : Sym2 (Fin n) → Edge :=
  Sym2.lift ⟨fun a b => edge a.val b.val,fun _ _ => edge_comm _ _⟩

theorem rawPhysicalFinEdge_injective (n : ℕ) : Function.Injective (rawPhysicalFinEdge n) := by
  intro q r
  induction q using Sym2.ind with
  | mk a b =>
    induction r using Sym2.ind with
    | mk c d =>
      intro he
      change edge a.val b.val = edge c.val d.val at he
      obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := edge_eq_iff.mp he
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h₁,Fin.ext h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h₁,Fin.ext h₂⟩)

theorem physical_canonical_adjacency (g : Graph) (hg : Canonical g) (a b : ℕ) :
    adjacent g a b ↔ edge a b∈g := by
  constructor
  · rintro (h|h)
    · rwa [edge_of_le (hg _ h).le]
    · rwa [edge_comm,edge_of_le (hg _ h).le]
  · intro h
    by_cases hab : a≤b
    · exact Or.inl (edge_of_le hab ▸ h)
    · exact Or.inr (((edge_comm _ _).trans (edge_of_le (le_of_not_ge hab))) ▸ h)

theorem mem_c4_phase_host_physical_iff (n : ℕ) (g : Graph) (hg : Canonical g)
    (q : Sym2 (Fin n)) :
    q∈c4PhaseHost n g ↔ rawPhysicalFinEdge n q ∈ g.toFinset := by
  induction q using Sym2.ind with
  | mk a b =>
    classical
    unfold c4PhaseHost
    constructor
    · intro h
      have hSite := (Finset.mem_filter.mp h).2
      change decide (adjacent g a.val b.val) = true at hSite
      exact List.mem_toFinset.mpr ((physical_canonical_adjacency g hg _ _).mp
        (of_decide_eq_true hSite))
    · intro h
      have hAdjacent := (physical_canonical_adjacency g hg a.val b.val).mpr
        (List.mem_toFinset.mp h)
      exact Finset.mem_filter.mpr ⟨@Finset.mem_univ _ (c4Sym2Fintype n) _, decide_eq_true hAdjacent⟩

theorem true_shared_clock_c4_cascade_bound {d : ℕ}
    (n : ℕ) (g : Graph) (hg : g.Nodup) (hCanon : Canonical g)
    (label : Fin d → Offer) (i : Fin d)
    (x : RawTwoTape d) (hx : Function.Injective x) :
    c4PhaseRepivot n d g label i x ≤
      3*(actualActiveDeleteTrace (g.toFinset,g.toFinset) (trueResampleSchedule label i x)).length := by
  let A := (scan g (c4PhaseOrder label (hybrid x d))).1
  let B := (scan g (c4PhaseOrder label (hybrid (pointSwap i x) d))).1
  let F := c4PhaseHost n A
  let G := c4PhaseHost n B
  have hA : Canonical A := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  have hB : Canonical B := fun e he => hCanon e (mem_of_mem_scan _ _ he)
  let U := (F\G)∪(G\F)
  let V := (A.toFinset\B.toFinset)∪(B.toFinset\A.toFinset)
  have hCard : U.card ≤ V.card := by
    apply Finset.card_le_card_of_injOn (rawPhysicalFinEdge n)
    · intro q hq
      simpa only [U,V,F,G,Finset.mem_coe,Finset.mem_union,Finset.mem_sdiff,
        mem_c4_phase_host_physical_iff n A hA,mem_c4_phase_host_physical_iff n B hB] using hq
    · exact (rawPhysicalFinEdge_injective n).injOn
  have hDis : Disjoint (F\G) (G\F) := by
    apply Finset.disjoint_left.mpr
    intro e ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  have hEq : U.card=(F\G).card+(G\F).card := Finset.card_union_of_disjoint hDis
  have hc := true_shared_clock_active_trace_physical_bound g hg label i x hx
  change V.card ≤ _ at hc
  have hBnd := hCard.trans hc
  rw [hEq] at hBnd
  change (((F\G).card+(G\F).card:ℕ):ℝ) ≤ _
  exact_mod_cast hBnd


end
end JSP960.TrueFourCycle

