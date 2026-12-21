module

public import RemovalTerminalLawEarlyTrackingBFLBalance
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants
open scoped BigOperators

/-- The two earliest vertices in any selected set consume at most one
incoming test between them, improving the raw two-per-vertex bound by
three. This sharp correction is useful for four-root backward examples. -/
theorem ladder_induced_card_le_two_sub_three (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (U : Finset ℕ) (E : Finset Edge) (hU : 2≤U.card)
    (h : ∀ e∈E,e∈s.edges ∧ e.1∈U ∧ e.2∈U) :
    E.card+3≤2*U.card := by
  classical
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  let a := U.min' hne
  have ha : a∈U := Finset.min'_mem U hne
  let B := U.erase a
  have hB : 0<B.card := by
    have h₀ := Finset.card_erase_add_one ha
    change B.card+1=U.card at h₀
    omega
  let b := B.min' (Finset.card_pos.mp hB)
  have hb : b∈B := Finset.min'_mem B _
  let C := B.erase b
  let F (y : ℕ) := E.filter (fun e => e.2=y)
  have hsub (y : ℕ) : F y ⊆ ladderIncoming s y := by
    intro e he
    obtain ⟨hE,hy⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(h e hE).1,hy⟩
  have ha0 : F a=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he,hee⟩ := Finset.mem_filter.mp he
    have h₁ := (hs.2.1 _ (h _ he).1).1
    have h₂ : U.min' hne≤e.1 := Finset.min'_le U _ (h _ he).2.1
    change a≤e.1 at h₂
    omega
  have hb1 : (F b).card≤1 := by
    have hcap : F b⊆{(a,b)} := by
      intro e he
      obtain ⟨hE,hb'⟩ := Finset.mem_filter.mp he
      have hj := h e hE
      have hlt := (hs.2.1 _ hj.1).1
      have hx : e.1=a := by
        by_cases hxa : e.1=a
        · exact hxa
        · have hmb : e.1∈B := Finset.mem_erase.mpr ⟨hxa,hj.2.1⟩
          have hm : b≤e.1 := Finset.min'_le B _ hmb
          omega
      apply Finset.mem_singleton.mpr
      exact Prod.ext hx hb'
    exact (Finset.card_le_card hcap).trans (by simp)
  have hcard : E.card=∑ y ∈ U,(F y).card :=
    Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (fun e he => (h e he).2.2)
  have hsplit₁ : (∑ y ∈ B,(F y).card)+(F a).card=∑ y ∈ U,(F y).card :=
    Finset.sum_erase_add U (fun y => (F y).card) ha
  have hsplit₂ : (∑ y ∈ C,(F y).card)+(F b).card=∑ y ∈ B,(F y).card :=
    Finset.sum_erase_add B (fun y => (F y).card) hb
  have hC : (∑ y ∈ C,(F y).card)≤2*C.card := by
    calc
      _ ≤ ∑ _y ∈ C,(2:ℕ) := Finset.sum_le_sum fun y _ => (Finset.card_le_card (hsub y)).trans (hi y)
      _ = _ := by simp [mul_comm]
  have hc₁ : B.card+1=U.card := Finset.card_erase_add_one ha
  have hc₂ : C.card+1=B.card := Finset.card_erase_add_one hb
  rw [ha0,Finset.card_empty] at hsplit₁
  omega


def selectedInside (W : Finset ℕ) (E : Finset Edge) : Finset Edge :=
  E.filter (fun e => e.1∈W ∧ e.2∈W)

def selectedLost (W : Finset ℕ) (E : Finset Edge) : Finset Edge :=
  E.filter (fun e => e.1∈W ∨ e.2∈W)

def selectedRemaining (W : Finset ℕ) (E : Finset Edge) : Finset Edge :=
  E.filter (fun e => ¬(e.1∈W ∨ e.2∈W))

def ladderTestedDegree (E : Finset Edge) (x : ℕ) : ℕ :=
  (E.filter (fun e => e.1=x ∨ e.2=x)).card

/-- Summing degrees of discarded vertices counts an incident tested edge
once and adds one extra exactly for an edge internal to the deletion set. -/
theorem selectedLoss_degree_double_count (W : Finset ℕ) (E : Finset Edge)
    (hcanon : ∀ e∈E,e.1<e.2) :
    (∑ x ∈ W, ladderTestedDegree E x) =
      (selectedLost W E).card+(selectedInside W E).card := by
  classical
  unfold ladderTestedDegree selectedLost selectedInside
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm (s:=W) (t:=E),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hne := (hcanon e he).ne
  have h1 (x : ℕ) : (if e.1=x ∨ e.2=x then (1:ℕ) else 0) =
      (if x=e.1 then 1 else 0)+(if x=e.2 then 1 else 0) := by
    by_cases hx : x=e.1 <;> by_cases hy : x=e.2
    · exact (hne (hx.symm.trans hy)).elim
    · simp [hx,hne]
    · simp [hy,Ne.symm hne]
    · simp [hx,hy,eq_comm]
  simp_rw [h1]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  by_cases h1 : e.1∈W <;> by_cases h2 : e.2∈W <;> simp [h1,h2]

theorem selectedRemaining_add_lost (W : Finset ℕ) (E : Finset Edge) :
    (selectedRemaining W E).card+(selectedLost W E).card=E.card := by
  have h := Finset.card_filter_add_card_filter_not (s:=E) (fun e => e.1∈W ∨ e.2∈W)
  exact (Nat.add_comm _ _).trans h

/-- Exact backward balance for four-root tested graphs in a two-incoming
ladder when each unrooted vertex has degree four and the full graph has
2m+3 tested edges. These are the concrete all-1 adjacent-terminal-root
parameters. Density is compared by integer cross multiplication. -/
theorem backward_balance_four_regular (s : LadderState) (hs : LadderGood s)
    (hi : LadderIncomingTwo s) (U : Finset ℕ) (E : Finset Edge)
    (hU : 2≤U.card) (hL : E⊆s.edges) (hE : E.card=2*U.card+3)
    (hdeg : ∀ v∈U, ladderTestedDegree E v=4) :
    ∀ W⊆U, U.card*(selectedRemaining W E).card ≤ E.card*(U.card-W.card) := by
  classical
  intro W hW
  let q := W.card
  let m := U.card
  let a := (selectedRemaining W E).card
  let b := (selectedInside W E).card
  have hdegW : ∑ v ∈ W, ladderTestedDegree E v = 4*q := by
    rw [Finset.sum_congr rfl (fun v hv => hdeg v (hW hv)),Finset.sum_const,nsmul_eq_mul]
    change q*4=4*q
    omega
  have hD := selectedLoss_degree_double_count W E (fun e he => (hs.2.1 _ (hL he)).1)
  rw [hdegW] at hD
  have hc := selectedRemaining_add_lost W E
  have hqm : q≤m := Finset.card_le_card hW
  have hm2 : 2≤m := hU
  have hEm : E.card=2*m+3 := hE
  have hRel : a+4*q=2*m+3+b := by
    change a+(selectedLost W E).card=E.card at hc
    change 4*q=(selectedLost W E).card+b at hD
    omega
  change m*a≤E.card*(m-q)
  by_cases hq0 : q=0
  · rw [hq0,Nat.sub_zero,Nat.mul_comm E.card m]
    change a+(selectedLost W E).card=E.card at hc
    exact Nat.mul_le_mul_left m (show a≤E.card by omega)
  by_cases hq1 : q=1
  · have hb0 : b=0 := by
      have hnot : selectedInside W E=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hE',h1,h2⟩ := Finset.mem_filter.mp he
        have hh : W.card≤1 := by omega
        have h12 := Finset.card_le_one_iff.mp hh h1 h2
        exact (hs.2.1 e (hL hE')).1.ne h12
      simp [b,hnot]
    have ha : a≤2*(m-q)+1 := by omega
    have hm : m≤3*(m-q) := by omega
    have h1 := Nat.mul_le_mul_left m ha
    have h2 : m*(2*(m-q)+1)≤E.card*(m-q) := by
      rw [hEm,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      have h3 : m*(2*(m-q))=(2*m)*(m-q) := by ring
      rw [h3]
      exact Nat.add_le_add_left hm _
    exact h1.trans h2
  have hq : 2≤q := by omega
  have hb : b+3≤2*q := by
    apply ladder_induced_card_le_two_sub_three s hs hi W (selectedInside W E) hq
    intro e he
    have hh := Finset.mem_filter.mp he
    exact ⟨hL hh.1,hh.2⟩
  have ha : a≤2*(m-q) := by omega
  refine (Nat.mul_le_mul_left m ha).trans ?_
  have he : m*(2*(m-q))=(2*m)*(m-q) := by ring
  rw [he]
  exact Nat.mul_le_mul_right _ (by omega)

end JSP960.RemovalTerminalLaw
