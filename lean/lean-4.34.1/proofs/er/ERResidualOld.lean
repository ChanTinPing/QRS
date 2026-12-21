module

public import ERResidualJoint
public import ERReportLateOldBudget
public import ERReportOldStage
@[expose] public section

/-! Uniform control after removing the nominated star. An empty
sibling list loses a hole but its offer carries no information. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

private theorem no_information {W O : Type} [Fintype W] [Fintype O] [Subsingleton O]
    (q : Probe.Law W) (K : W → Probe.Law O) (o : O) :
    Response.SATGraph.posterior q K o = q := by
  have unit (r : Probe.Law O) : r.w o = 1 := by
    have he : (univ : Finset O) = {o} := by ext x; simp [Subsingleton.elim x o]
    simpa only [he, sum_singleton] using r.total
  apply law_ext
  intro f
  simpa only [unit,one_mul] using posterior_avg q K o f

variable [Nonempty A]
def oldOffer {I S L W U V F : Type} {rev : A → A} {h t : ℕ}
    [Fintype I] [Nonempty I] [Fintype S] [Fintype W] [Fintype U] [Fintype V]
    (M : SingleWindowData rev I S L W U V h) (word : F → Fin t → A)
    (w : W) (u : F) : Probe.Law (Fin t → I) :=
  (onePoolTable (A:=A) M.numbering).kernel M.words (rev ∘ word u) w

theorem old_move {d : ℝ} (hd : 0 < d) (l K : ℕ) {p₀ : ℝ} (hp : 0 < p₀) (hp₁ : p₀ ≤ 1)
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n ≤ N d l i, ∀ t ≤ K,
      ∀ {I S L W U V F : Type} {rev : A → A} {h : ℕ}
      [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V] [Fintype F]
      [Nonempty I] [Nonempty S] [NeZero (depths i)]
      (M : SingleWindowData rev I S L W U V h)
      (fresh : Probe.Law F) (word : F → Fin t → A),
      Fintype.card S ≤ Fintype.card (Slots (n*B l)) →
      Fintype.card I = reserveSlots l i + t - 1 →
      (∀ w a, actualOldFloor l p₀ i + t ≤ (M.pool w).stock a) →
      jointGap M fresh (oldOffer M word) (depths i) g < ε := by
  have hc : 0 < (12/p₀)^K := by positivity
  filter_upwards [multiplier_move hd l hc g hε,actual_late_old_budget l K hp hp₁] with i move budget
  intro n hn t ht I S L W U V F rev h _ _ _ _ _ _ _ _ _ _ M fresh word hS hI room
  rw [jointGap_eq]
  by_cases t0 : t = 0
  · subst t
    simp only [paidGap,no_information,sub_self,abs_zero,avg_const]
    exact hε
  obtain ⟨hl,_,cap⟩ := budget t ht
  apply move n hn M _ (Probe.uniform (Fin t → I)) (fun _ => by unfold Probe.uniform; positivity)
  · intro y w
    refine (actual_offer_cap (onePoolTable M.numbering) M.words M.pool
      (fun x => onePoolTable_exact M.holes (M.pool x) (M.common x)) fresh word hl room y w).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [hI]; exact cap) ((Probe.uniform _).nonneg _)
  · have le : reserveSlots l i ≤ Fintype.card I := by omega
    refine div_le_div₀ (by positivity) ?_ ?_ (by exact_mod_cast le)
    · rw [Fintype.card_prod,Fintype.card_prod]
      exact_mod_cast Nat.mul_le_mul_right (Fintype.card A) hS
    · have pos : 0 < reserveSlots l i := by
        have := B_pos l
        unfold reserveSlots
        omega
      exact_mod_cast pos

#print axioms old_move
end Response.ERLower.Macro
