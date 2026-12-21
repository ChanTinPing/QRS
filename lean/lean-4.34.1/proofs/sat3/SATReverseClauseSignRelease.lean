module

public import SATReverseClauseSignBlind
public import SATReverseFixedReplyPrice
@[expose] public section

/-! When clause signs are not public the clause reader cannot observe
the sign of the entry. The entire distribution of the output, not
just the posterior means, is invariant under a flip of this sign. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

theorem FullReader.erase_clause (E : FullReader Γ) (h : CountableFixed d Γ)
    (p : SignalPort d) : E.trueRead h true (eraseEntry d p) = E.trueRead h true p := by
  have eq : realInputs h true (eraseEntry d p) = realInputs h true p := by
    rcases p with ⟨⟨n,w⟩,i⟩
    funext k
    change OtherSlots i at k
    have hk : k.val ≠ i := k.property
    simp only [realInputs,eraseEntry,ite_eq_right hk]
  unfold trueRead
  rw [eq]
  rfl

theorem FullReader.comp_erase (E : FullReader Γ) (h : CountableFixed d Γ) (P : Measure (SignalPort d)) :
    fromCountable (E.trueRead h true) ∘ₘ P.map (eraseEntry d) =
    fromCountable (E.trueRead h true) ∘ₘ P := by
  let K := fromCountable (E.trueRead h true)
  ext U hU
  rw [Measure.bind_apply hU K.aemeasurable,Measure.bind_apply hU K.aemeasurable]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  apply lintegral_congr
  intro p
  exact congrArg (fun M : Measure (Output d) => M U) (E.erase_clause h p)

theorem CountableFixed.clause_blind (h : CountableFixed d Γ)
    (q : LiteralEdgeReport d) (hl : ∀ s, Live (s,q)) :
    h.reply true (true,q) = h.reply true (false,q) := by
  obtain ⟨E⟩ := h.has_reader
  have h0 : (actualDraw true (true,q)).map (eraseEntry d) =
      (actualDraw true (false,q)).map (eraseEntry d) := by
    unfold actualDraw
    rw [nativeLiteralWordSides_apply_clause]
    exact actual_clause_blind d q (fun s=>by rw [actualClauseSigned_socket]; exact hl s)
  apply Subtype.ext
  change (h.reply true (true,q) : Measure (Output d))=(h.reply true (false,q) : Measure (Output d))
  rw [E.fixed_reply h _ (hl true),E.fixed_reply h _ (hl false),
    ← E.comp_erase h (actualDraw true (true,q)),h0,E.comp_erase]

#print axioms CountableFixed.clause_blind
end Response.SATModel.ReverseReport
