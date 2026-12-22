module

public import TrueFourCycleTrueMixedPaidOrder
@[expose] public section

/-! A fixed job occurs in one contiguous block of each monotone
retained chain. Subdivision therefore preserves physical adjacency,
not merely the ordered-clock inequalities. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped BigOperators List
noncomputable section

variable {X : Type*}

theorem clockJobPiece_chain {J : ℕ} (job : X → Fin J) (p : List X)
    (R : X → X → Prop) (hJob : p.Pairwise (fun a b => job a ≤ job b))
    (hP : p.IsChain R) (j : Fin J) :
    (clockJobPiece job p j).IsChain R := by
  induction p with
  | nil => simp [clockJobPiece]
  | cons x xs ih =>
    obtain ⟨hPrev,hJobXs⟩ := List.pairwise_cons.mp hJob
    by_cases hX : job x = j
    · change ((x::xs).filter (fun a => decide (job a = j))).IsChain R
      rw [List.filter_cons,ite_eq_left (decide_eq_true hX)]
      cases xs with
      | nil => simp
      | cons y ys =>
        obtain ⟨hXY,hTail⟩ := List.isChain_cons_cons.mp hP
        by_cases hY : job y = j
        · have hSub := ih hJobXs hTail
          change (((y::ys).filter (fun a => decide (job a = j))).IsChain R) at hSub
          rw [List.filter_cons,ite_eq_left (decide_eq_true hY)] at hSub
          rw [List.filter_cons,ite_eq_left (decide_eq_true hY)]
          exact List.isChain_cons_cons.mpr ⟨hXY,hSub⟩
        · have hXY' : j < job y := lt_of_le_of_ne
            (hX ▸ hPrev _ List.mem_cons_self) (Ne.symm hY)
          have hNone : ((y::ys).filter (fun a => decide (job a = j))) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro z hz hEq
            have hTag := of_decide_eq_true hEq
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hY hTag
            · exact (not_lt_of_ge ((List.pairwise_cons.mp hJobXs).1 z hz))
                (hTag.symm ▸ hXY')
          rw [hNone]
          simp
    · change ((x::xs).filter (fun a => decide (job a = j))).IsChain R
      rw [List.filter_cons,ite_eq_right (by simpa using hX)]
      exact ih hJobXs hP.tail

theorem clockJobPiece_length_sum {J : ℕ} (job : X → Fin J) (p : List X) :
    (∑ j : Fin J, (clockJobPiece job p j).length) = p.length := by
  classical
  induction p with
  | nil => simp [clockJobPiece]
  | cons x xs ih =>
    have hC (j : Fin J) :
        (clockJobPiece job (x::xs) j).length =
          (if job x = j then 1 else 0) + (clockJobPiece job xs j).length := by
      by_cases h : job x = j <;> simp [clockJobPiece,h,Nat.add_comm]
    simp only [hC,Finset.sum_add_distrib,ih,List.length_cons]
    have hS : (∑ j : Fin J, if job x = j then 1 else 0) = 1 := by simp
    rw [hS,Nat.add_comm]

theorem actual_mixed_chain_length_under_job_caps {J : ℕ} (job : X → Fin J)
    (kind : X → Offer) (p : List X) (prio : Fin J → Offer → ℝ)
    (S : Finset Offer) (l : ℕ)
    (hAdj : p.IsChain (fun x y => OfferAdj (kind x) (kind y)))
    (hJob : p.Pairwise (fun a b => job a ≤ job b))
    (hOrder : ∀ j, (clockJobPiece job p j).Pairwise (fun a b => prio j (kind b) < prio j (kind a)))
    (hOff : ∀ x ∈ p, kind x ∈ S)
    (hCap : ∀ j, ¬ rawOfferWalkWithin S (prio j) l) :
    p.length ≤ J*l := by
  have hLen (j : Fin J) : (clockJobPiece job p j).length ≤ l := by
    by_contra! h
    let q := clockJobPiece job p j
    have hA := clockJobPiece_chain job p _ hJob hAdj j
    have hS : (q.take l) <+ p := (List.take_prefix _ _).sublist.trans
      (List.filter_sublist (l:=p) (p:=fun x => decide (job x = j)))
    apply hCap j
    have hQ : l ≤ q.length := h.le
    refine ⟨(q.take l).map kind,by simp [Nat.min_eq_left hQ],?_ ,?_ ,?_⟩
    · intro T hT
      obtain ⟨a,ha,haEq⟩ := List.mem_map.mp hT
      exact haEq ▸ hOff a (hS.subset ha)
    · simpa only [List.isChain_map] using hA.take l
    · rw [List.pairwise_map]
      exact (hOrder j).sublist (List.take_prefix _ _).sublist
  rw [← clockJobPiece_length_sum job p]
  exact (Finset.sum_le_sum (fun j _ => hLen j)).trans (by simp)

end
end JSP960.TrueFourCycle

