module

public import BookPrivateCavitySameMStaticTrueDegreeGatePhysicalFork
public import TrueFourCycleIndependentOffFreshForkOrderChainAntitone
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_fresh_actual_fork_slot_equiv_exact (T : Finset Offer) (d : ℕ)
    (e : Edge) (p : Option Offer) (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p) :
    let P := degreeGatePositiveSelected (degreeGateDirectRoster T d e p) m n
    ∃ k, k≤m.1.length ∧ k≤n.1.length ∧
      ∃ f : DegreeGateForkSlots k (m.1.length-k) (n.1.length-k) ≃ ↥P,
      ∀ (x : ↥P→ℝ) (s : ℝ),
        let C := degreeGateRestrictedTapeExtend (Subtype.val : ↥P→DegreeGateWordOffer) x
        (∀ q,0<x q ∧ x q≤s) → Function.Injective x →
        ((DegreeGatePositiveSpine C s m.1 ∧ DegreeGatePositiveSpine C s n.1) ↔
          DegreeGateForkOrdered (x∘f)) := by
  intro P
  obtain ⟨k,hkM,hkN,hk⟩ := degree_gate_shared_has_cut m.1 n.1
  let l := m.1.length-k
  let r := n.1.length-k
  let M (i : Fin m.1.length) : ↥P := ⟨degreeGateAncestorAt m.1 i, by
    have ha := (degree_gate_ancestor_at_all _ _).mpr ⟨i,rfl⟩
    exact mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p m _ hm ha,Or.inl ha⟩⟩
  let N (i : Fin n.1.length) : ↥P := ⟨degreeGateAncestorAt n.1 i, by
    have ha := (degree_gate_ancestor_at_all _ _).mpr ⟨i,rfl⟩
    exact mem_filter.mpr ⟨degree_gate_roster_ancestral T d e p n _ hn ha,Or.inr ha⟩⟩
  have hMN (i j) (h : M i=N j) : i.1=j.1 ∧ i.1<k := by
    have he : degreeGateAncestorAt m.1 i=degreeGateAncestorAt n.1 j := congrArg Subtype.val h
    have hi := (degree_gate_common_ancestor_indices _ _ i j he).1
    have hh : DegreeGateSharedIndex m.1 n.1 i.1 := by
      have hiN : i.1<n.1.length := hi.symm ▸ j.2
      refine ⟨i.2,hiN,?_⟩
      exact he.trans (congrArg (degreeGateAncestorAt n.1) (Fin.ext hi)).symm
    exact ⟨hi,(hk _).mp hh⟩
  have hMN' (i j) (he : i.1=j.1) (hi : i.1<k) : M i=N j := by
    obtain ⟨_,_,h''⟩ := (hk i.1).mpr hi
    apply Subtype.ext
    exact h''.trans (congrArg (degreeGateAncestorAt n.1) (Fin.ext he))
  let mL (i : Fin l) : Fin m.1.length := ⟨k+i.1,by have H := i.2; dsimp [l] at H; omega⟩
  let nR (i : Fin r) : Fin n.1.length := ⟨k+i.1,by have H := i.2; dsimp [r] at H; omega⟩
  let mT (i : Fin k) : Fin m.1.length := ⟨i.1,i.2.trans_le hkM⟩
  let nT (i : Fin k) : Fin n.1.length := ⟨i.1,i.2.trans_le hkN⟩
  let F : DegreeGateForkSlots k l r→↥P := Sum.elim
    (Sum.elim (fun i=>M (mL i)) (fun i=>N (nR i))) (fun i=>M (mT i))
  have hMInj : Function.Injective M := fun _ _ h=>degree_gate_ancestor_at_injective _
    (congrArg (Subtype.val : ↥P→DegreeGateWordOffer) h)
  have hNInj : Function.Injective N := fun _ _ h=>degree_gate_ancestor_at_injective _
    (congrArg (Subtype.val : ↥P→DegreeGateWordOffer) h)
  have hF : Function.Bijective F := by
    constructor
    · rintro ((a|a)|a) ((b|b)|b) h
      · apply congrArg (fun z=>Sum.inl (Sum.inl z))
        apply Fin.ext
        have he := congrArg Fin.val (hMInj (show M (mL a)=M (mL b) from h))
        dsimp [mL] at he
        omega
      · have h := (hMN (mL a) (nR b) h).2
        dsimp [mL] at h
        omega
      · have h := congrArg Fin.val (hMInj (show M (mL a)=M (mT b) from h))
        have hb := b.2
        dsimp [mL,mT] at h
        omega
      · have h := (hMN (mL b) (nR a) h.symm).2
        dsimp [mL] at h
        omega
      · apply congrArg (fun z=>Sum.inl (Sum.inr z))
        apply Fin.ext
        have he := congrArg Fin.val (hNInj (show N (nR a)=N (nR b) from h))
        dsimp [nR] at he
        omega
      · have h := (hMN (mT b) (nR a) h.symm).1
        have hb := b.2
        dsimp [nR,mT] at h
        omega
      · have h := congrArg Fin.val (hMInj (show M (mT a)=M (mL b) from h))
        have ha := a.2
        dsimp [mT,mL] at h
        omega
      · have h := (hMN (mT a) (nR b) h).1
        have ha := a.2
        dsimp [nR,mT] at h
        omega
      · apply congrArg Sum.inr
        have he := congrArg Fin.val (hMInj (show M (mT a)=M (mT b) from h))
        exact Fin.ext he
    · intro z
      rcases (mem_filter.mp z.2).2 with h|h
      · obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp h
        have hZi : M i=z := Subtype.ext hi
        by_cases hI : i.1<k
        · exact ⟨.inr ⟨i.1,hI⟩,hZi⟩
        · let j : Fin l := ⟨i.1-k,by have h := i.2; dsimp [l]; omega⟩
          have he : mL j=i := by apply Fin.ext; dsimp [j,mL]; omega
          exact ⟨.inl (.inl j),show M (mL j)=z from he.symm ▸ hZi⟩
      · obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp h
        have hZi : N i=z := Subtype.ext hi
        by_cases hI : i.1<k
        · let j : Fin k := ⟨i.1,hI⟩
          refine ⟨.inr j,?_⟩
          exact (hMN' (mT j) i rfl hI).trans hZi
        · let j : Fin r := ⟨i.1-k,by have h := i.2; dsimp [r]; omega⟩
          have he : nR j=i := by apply Fin.ext; dsimp [j,nR]; omega
          exact ⟨.inl (.inr j),show N (nR j)=z from he.symm ▸ hZi⟩
  let E : DegreeGateForkSlots k l r ≃ ↥P := Equiv.ofBijective F hF
  let J : DegreeGateForkSlots k l r ≃ DegreeGateForkSlots k l r :=
    Equiv.sumCongr (Equiv.sumCongr Fin.revPerm Fin.revPerm) Fin.revPerm
  refine ⟨k,hkM,hkN,J.trans E,?_⟩
  intro x s C hWin hX
  have hVal (q : ↥P) : C q.1=x q := Subtype.val_injective.extend_apply _ _ _
  constructor
  · rintro ⟨hM,hN⟩
    have hAM : StrictAnti (x∘M) := by
      intro i j h
      have hLe := (degree_gate_spine_priority_antitone C s m.1 hM).1 h.le
      change C (M j).1 ≤ C (M i).1 at hLe
      rw [hVal,hVal] at hLe
      exact lt_of_le_of_ne hLe (fun he=>h.ne (hMInj (hX he)).symm)
    have hAN : StrictAnti (x∘N) := by
      intro i j h
      have hLe := (degree_gate_spine_priority_antitone C s n.1 hN).1 h.le
      change C (N j).1 ≤ C (N i).1 at hLe
      rw [hVal,hVal] at hLe
      exact lt_of_le_of_ne hLe (fun he=>h.ne (hNInj (hX he)).symm)
    constructor
    · intro i j h
      apply hAM
      show k+j.rev.1 < k+i.rev.1
      exact Nat.add_lt_add_left (Fin.rev_lt_rev.mpr h) _
    constructor
    · intro i j h
      apply hAN
      show k+j.rev.1 < k+i.rev.1
      exact Nat.add_lt_add_left (Fin.rev_lt_rev.mpr h) _
    constructor
    · intro i j h
      apply hAM
      show j.rev.1 < i.rev.1
      exact Fin.rev_lt_rev.mpr h
    · intro i j
      rcases i with i|i
      · apply hAM
        show j.rev.1 < k+i.rev.1
        exact j.rev.2.trans_le (Nat.le_add_right _ _)
      · change x (N (nR i.rev)) < x (M (mT j.rev))
        rw [hMN' (mT j.rev) (nT j.rev) rfl j.rev.2]
        apply hAN
        show j.rev.1 < k+i.rev.1
        exact j.rev.2.trans_le (Nat.le_add_right _ _)
  
  · intro hO
    let K (i : ℕ) : ℝ := if hi : i<k then x (M (mT ⟨i,hi⟩)) else 0
    let L (i : ℕ) : ℝ := if hi : i<l then x (M (mL ⟨i,hi⟩)) else 0
    let R (i : ℕ) : ℝ := if hi : i<r then x (N (nR ⟨i,hi⟩)) else 0
    have hK (i j) (hi : i<k) (hj : j<k) (hij : i<j) : K j<K i := by
      simp only [K,dite_eq_left hi,dite_eq_left hj]
      have he : (⟨j,hj⟩ : Fin k).rev < (⟨i,hi⟩ : Fin k).rev :=
        Fin.rev_lt_rev.mpr hij
      have hp := hO.2.2.1 he
      change x (M (mT (⟨j,hj⟩ : Fin k).rev.rev)) < x (M (mT (⟨i,hi⟩ : Fin k).rev.rev)) at hp
      simpa using hp
    have hL (i j) (hi : i<l) (hj : j<l) (hij : i<j) : L j<L i := by
      simp only [L,dite_eq_left hi,dite_eq_left hj]
      have he : (⟨j,hj⟩ : Fin l).rev < (⟨i,hi⟩ : Fin l).rev :=
        Fin.rev_lt_rev.mpr hij
      have hp := hO.1 he
      change x (M (mL (⟨j,hj⟩ : Fin l).rev.rev)) < x (M (mL (⟨i,hi⟩ : Fin l).rev.rev)) at hp
      simpa using hp
    have hR (i j) (hi : i<r) (hj : j<r) (hij : i<j) : R j<R i := by
      simp only [R,dite_eq_left hi,dite_eq_left hj]
      have he : (⟨j,hj⟩ : Fin r).rev < (⟨i,hi⟩ : Fin r).rev :=
        Fin.rev_lt_rev.mpr hij
      have hp := hO.2.1 he
      change x (N (nR (⟨j,hj⟩ : Fin r).rev.rev)) < x (N (nR (⟨i,hi⟩ : Fin r).rev.rev)) at hp
      simpa using hp
    have hKL (i j) (hi : i<k) (hj : j<l) : L j<K i := by
      simp only [K,L,dite_eq_left hi,dite_eq_left hj]
      have hp := hO.2.2.2 (Sum.inl (⟨j,hj⟩ : Fin l).rev) (⟨i,hi⟩ : Fin k).rev
      change x (M (mL (⟨j,hj⟩ : Fin l).rev.rev)) < x (M (mT (⟨i,hi⟩ : Fin k).rev.rev)) at hp
      simpa using hp
    have hKR (i j) (hi : i<k) (hj : j<r) : R j<K i := by
      simp only [K,R,dite_eq_left hi,dite_eq_left hj]
      have hp := hO.2.2.2 (Sum.inr (⟨j,hj⟩ : Fin r).rev) (⟨i,hi⟩ : Fin k).rev
      change x (N (nR (⟨j,hj⟩ : Fin r).rev.rev)) < x (M (mT (⟨i,hi⟩ : Fin k).rev.rev)) at hp
      simpa using hp
    have hML (i : Fin m.1.length) :
        C (degreeGateAncestorAt m.1 i)=(if i.1<k then K i.1 else L (i.1-k)) := by
      rw [show C (degreeGateAncestorAt m.1 i)=x (M i) from hVal (M i)]
      by_cases hi : i.1<k
      · simp only [ite_eq_left hi,K,dite_eq_left hi]
        exact congrArg (x∘M) (Fin.ext rfl)
      · have hi' : i.1-k<l := by have H := i.2; dsimp [l]; omega
        simp only [ite_eq_right hi,L,dite_eq_left hi']
        exact congrArg (x∘M) (Fin.ext (by dsimp [mL]; omega))
    have hNR (i : Fin n.1.length) :
        C (degreeGateAncestorAt n.1 i)=(if i.1<k then K i.1 else R (i.1-k)) := by
      rw [show C (degreeGateAncestorAt n.1 i)=x (N i) from hVal (N i)]
      by_cases hi : i.1<k
      · simp only [ite_eq_left hi,K,dite_eq_left hi]
        exact congrArg x ((hMN' (mT ⟨i.1,hi⟩) i rfl hi).symm)
      · have hi' : i.1-k<r := by have H := i.2; dsimp [r]; omega
        simp only [ite_eq_right hi,R,dite_eq_left hi']
        exact congrArg (x∘N) (Fin.ext (by dsimp [nR]; omega))
    have hML' := off_fresh_fork_order_chain_antitone k l K L hK hL hKL
    have hNR' := off_fresh_fork_order_chain_antitone k r K R hK hR hKR
    refine ⟨off_fresh_positive_spine_of_order C s m.1 ?_ ?_ ?_,
      off_fresh_positive_spine_of_order C s n.1 ?_ ?_ ?_⟩
    · intro i
      exact (hVal (M i)).symm ▸ (hWin (M i)).1
    · intro i
      exact (hVal (M i)).symm ▸ (hWin (M i)).2
    · intro i j hij
      dsimp only
      rw [hML,hML]
      let i' : Fin (k+l) := ⟨i.1,by have hi := i.2; dsimp [l]; omega⟩
      let j' : Fin (k+l) := ⟨j.1,by have hj := j.2; dsimp [l]; omega⟩
      exact hML' (show i'≤j' from hij)
    · intro i
      exact (hVal (N i)).symm ▸ (hWin (N i)).1
    · intro i
      exact (hVal (N i)).symm ▸ (hWin (N i)).2
    · intro i j hij
      dsimp only
      rw [hNR,hNR]
      let i' : Fin (k+r) := ⟨i.1,by have hi := i.2; dsimp [r]; omega⟩
      let j' : Fin (k+r) := ⟨j.1,by have hj := j.2; dsimp [r]; omega⟩
      exact hNR' (show i'≤j' from hij)

#print axioms off_fresh_actual_fork_slot_equiv_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
