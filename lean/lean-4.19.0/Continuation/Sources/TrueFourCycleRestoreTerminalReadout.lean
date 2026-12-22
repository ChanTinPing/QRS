module

public import TrueFourCycleRestoreLiteralGate
public import TrueFourCycleRestoreRankClock
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.ChronologicalScan JSP960.CodegreeMomentAssembly
open scoped BigOperators Classical
noncomputable section

theorem restore_prior_eq_full {V : Type*} [LinearOrder V]
    (L : List Offer) (prio : Offer → V) (t : V)
    (h : ∀ T∈L,prio T<t) : prior prio t L=L := by
  unfold JSP960.BookJointSurvival.ChronologicalScan.prior
  apply List.filter_eq_self.mpr
  intro T hT
  exact decide_eq_true (h T hT)

theorem restore_terminal_no_force_iff {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (t : V) (hTime : ∀ T∈L,prio T<t) (e : Edge) :
    restoreForceSafe off g L prio {e} t ↔
      ∀ T∈L,off T=true → accepted g L T → e∉T.edges := by
  constructor
  · intro h T hT hOff hAcc
    exact h T hT hOff (hTime T hT) hAcc e (mem_singleton_self e)
  · intro h T hT hOff _ hAcc f hf
    obtain rfl := mem_singleton.mp hf
    exact h T hT hOff hAcc

/-- The terminal ON bit is obtained by killing an actually accepted OFF-supported
    hit. All equalities here are on a common physical suffix order. -/
theorem restore_terminal_bit_from_off {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (t : V) (hTime : ∀ T∈L,prio T<t) (e : Edge)
    (hLeaf : untouched g L prio e t ↔
      restoreForceSafe off g L prio {e} t ∧ untouched g (restoreExterior off L) prio e t) :
    e∈(scan g L).1 ↔ e∈(scan g (restoreExterior off L)).1 ∧
      (∀ T∈L,off T=true → accepted g L T → e∉T.edges) := by
  have hOffTime : ∀ T∈restoreExterior off L,prio T<t :=
    fun T hT=>hTime T ((restore_mem_exterior _ _ _).mp hT).1
  unfold JSP960.BookJointSurvival.ChronologicalScan.untouched at hLeaf
  rw [restore_prior_eq_full _ _ _ hTime,restore_prior_eq_full _ _ _ hOffTime,
    restore_terminal_no_force_iff off g L prio t hTime e] at hLeaf
  exact hLeaf.trans and_comm

theorem restore_two_internal_terminal_no_force
    (off : Offer→Bool) (g : Graph) (L : List Offer) (T U : Offer)
    (hT : T∈L) (hU : U∈L)
    (hOnly : ∀ A∈L,off A=true ↔ A=T ∨ A=U) (e : Edge) :
    (∀ A∈L,off A=true → accepted g L A → e∉A.edges) ↔
      (accepted g L T → e∉T.edges) ∧ (accepted g L U → e∉U.edges) := by
  constructor
  · intro h
    exact ⟨h T hT ((hOnly T hT).mpr (Or.inl rfl)),
      h U hU ((hOnly U hU).mpr (Or.inr rfl))⟩
  · rintro ⟨hT',hU'⟩ A hA ho
    rcases (hOnly A hA).mp ho with rfl|rfl
    · exact hT'
    · exact hU'

theorem restore_terminal_pair_arithmetic (c : ℝ) (w : Bool) (A B A' B' : Prop)
    (ha : A' ↔ A ∧ w=false) (hb : B' ↔ B ∧ w=false) :
    (bit (decide A')-c)*(bit (decide B')-c) =
      restoreRimPair c (bit (decide A)) (bit (decide B)) w := by
  cases w <;> simp_all [restoreRimPair,bit]

/-- The four different rim labels split into two physical pairs. The chord
    may get killed by either gate, but it is not a rim coordinate. -/
theorem restore_two_internal_terminal_score
    {V : Type*} [LinearOrder V]
    (off : Offer→Bool) (g : Graph) (L : List Offer) (prio : Offer→V)
    (t : V) (hTime : ∀ T∈L,prio T<t) (T U : Offer) (hTL : T∈L) (hUL : U∈L)
    (hOnly : ∀ A∈L,off A=true ↔ A=T ∨ A=U)
    (e : Fin 4→Edge) (q : ℝ)
    (hT₀ : e 0∈T.edges) (hT₁ : e 1∈T.edges) (hT₂ : e 2∉T.edges) (hT₃ : e 3∉T.edges)
    (hU₀ : e 0∉U.edges) (hU₁ : e 1∉U.edges) (hU₂ : e 2∈U.edges) (hU₃ : e 3∈U.edges)
    (hLeaf : ∀ i,untouched g L prio (e i) t ↔
      restoreForceSafe off g L prio {e i} t ∧ untouched g (restoreExterior off L) prio (e i) t) :
    let x := fun i : Fin 4=>bit (decide (e i∈(scan g (restoreExterior off L)).1))
    (∏ i,(bit (decide (e i∈(scan g L).1))-q)) - (∏ i,(x i-q)) =
      restoreRimTwoScore q (x 0) (x 1) (x 2) (x 3)
        (decide (accepted g L T)) (decide (accepted g L U)) -
      restoreRimTwoScore q (x 0) (x 1) (x 2) (x 3) false false := by
  intro x
  have h (i : Fin 4) :
      e i∈(scan g L).1 ↔ e i∈(scan g (restoreExterior off L)).1 ∧
        ((accepted g L T → e i∉T.edges) ∧ (accepted g L U → e i∉U.edges)) :=
    (restore_terminal_bit_from_off off g L prio t hTime (e i) (hLeaf i)).trans
      (and_congr_right fun _=>restore_two_internal_terminal_no_force off g L T U hTL hUL hOnly (e i))
  have h0 : e 0∈(scan g L).1 ↔ e 0∈(scan g (restoreExterior off L)).1 ∧
      decide (accepted g L T)=false := by simpa [hT₀,hU₀] using h 0
  have h1 : e 1∈(scan g L).1 ↔ e 1∈(scan g (restoreExterior off L)).1 ∧
      decide (accepted g L T)=false := by simpa [hT₁,hU₁] using h 1
  have h2 : e 2∈(scan g L).1 ↔ e 2∈(scan g (restoreExterior off L)).1 ∧
      decide (accepted g L U)=false := by simpa [hT₂,hU₂] using h 2
  have h3 : e 3∈(scan g L).1 ↔ e 3∈(scan g (restoreExterior off L)).1 ∧
      decide (accepted g L U)=false := by simpa [hT₃,hU₃] using h 3
  simp only [Fin.prod_univ_four, restoreRimTwoScore]
  rw [show ∀ (u v w z : ℝ),(u*v)*w*z=(u*v)*(w*z) by intros; ring]
  have pair (i j : Fin 4) (w : Bool)
      (hi : e i∈(scan g L).1 ↔ e i∈(scan g (restoreExterior off L)).1 ∧ w=false)
      (hj : e j∈(scan g L).1 ↔ e j∈(scan g (restoreExterior off L)).1 ∧ w=false) :
      (bit (decide (e i∈(scan g L).1))-q)*(bit (decide (e j∈(scan g L).1))-q) =
        restoreRimPair q (x i) (x j) w := by
    cases w <;> simp [x,hi,hj,restoreRimPair,bit]
  rw [pair 0 1 _ h0 h1,pair 2 3 _ h2 h3]
  simp only [restoreRimPair, Bool.false_eq_true, ite_false]
  ring

end
end JSP960.TrueFourCycle
