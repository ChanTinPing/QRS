module

public import SATEnergyActualHistory
@[expose] public section

/-!
# A last request on one concrete signed local microbatch record

A child branch report includes its own cavity request history with the
parent absent, as well as its hard value. A clause sends only a request
to satisfy its own literal at the root: a child must be soft and unset
with a current false request, and the sibling must already be false.
Deleting one clause leaves the other incoming histories and the root
proposal/tie labels unchanged. The deterministic cover below uses this
same report, once as a whole and once with one clause omitted.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge

structure LocalChildClock where
  hard : Option Bool
  asks : BinaryRequests
  tie : ℕ → Bool
  fallback : Bool

namespace LocalChildClock

def soft (c : LocalChildClock) := c.hard = none
def hardFalse (c : LocalChildClock) := c.hard = some false
def softOldFalse (c : LocalChildClock) (r : ℕ) :=
  c.soft ∧ firstClock r c.asks < r ∧ clockBit r c.asks c.tie c.fallback = false
def falseAlready (c : LocalChildClock) (r : ℕ) := c.hardFalse ∨ c.softOldFalse r
def sendsFalse (c : LocalChildClock) (r : ℕ) := c.soft ∧ firstClock r c.asks = r ∧ c.asks r false

theorem sends_excludes_hard (c : LocalChildClock) (r : ℕ) (h : c.sendsFalse r) :
    ¬ c.hardFalse := by
  have h' := h.1
  unfold soft at h'
  simp [hardFalse,h']

theorem hard_excludes_softOld (c : LocalChildClock) (r : ℕ) (h : c.hardFalse) :
    ¬ c.softOldFalse r := by
  unfold hardFalse at h
  simp [softOldFalse,soft,h]

end LocalChildClock

structure LocalClauseClock where
  satisfies : Bool
  left : LocalChildClock
  right : LocalChildClock

namespace LocalClauseClock

def hit (c : LocalClauseClock) := c.left.hardFalse ∧ c.right.hardFalse
def sendsEither (c : LocalClauseClock) (r : ℕ) :=
  (c.left.sendsFalse r ∧ c.right.falseAlready r) ∨
    (c.right.sendsFalse r ∧ c.left.falseAlready r)
def request (c : LocalClauseClock) (r : ℕ) (b : Bool) := b = c.satisfies ∧ c.sendsEither r

theorem relay_no_initial_hit (c : LocalClauseClock) (r : ℕ) (h : c.sendsEither r) :
    ¬ c.hit := by
  intro hh
  rcases h with hl | hr
  · exact c.left.sends_excludes_hard r hl.1 hh.1
  · exact c.right.sends_excludes_hard r hr.1 hh.2

end LocalClauseClock

namespace LocalRootClock

variable {I : Type*} (offer : I → LocalClauseClock) (own : BinaryRequests)

def allowed (K : Set I) (r : ℕ) (b : Bool) :=
  own r b ∨ ∃ i ∈ K, (offer i).request r b
def isSoft (K : Set I) := ∀ i ∈ K, ¬ (offer i).hit
def stillSoft (K : Set I) (r : ℕ) :=
  isSoft offer K ∧ firstClock r (allowed offer own K) = r
def sends (K : Set I) (r : ℕ) (b : Bool) :=
  stillSoft offer own K r ∧ allowed offer own K r b

theorem stillSoft_remove {K K' : Set I} (hK : K' ⊆ K) (r : ℕ)
    (h : stillSoft offer own K r) : stillSoft offer own K' r := by
  refine ⟨fun i hi => h.1 i (hK hi),?_⟩
  apply le_antisymm (firstClock_le _ _)
  by_contra! hh
  have hx := firstClock_requests hh
  have hw : HasRequest (allowed offer own K) (firstClock r (allowed offer own K')) := by
    rcases hx with hv|hv
    · rcases hv with ha|⟨i,hi,he⟩
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ⟨i,hK hi,he⟩)
    · rcases hv with ha|⟨i,hi,he⟩
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr ⟨i,hK hi,he⟩)
  have he := firstClock_le_round hh hw
  rw [h.2] at he
  exact (not_le_of_gt hh) he

/-- Removing a tested clause cannot introduce earlier requests. A current
request of the full root is thus entirely covered by its own labels or
by one of the two genuine eligible marks on some tested old clause. -/
theorem same_history_last_request {K : Set I} {r : ℕ} {b : Bool}
    (h : sends offer own K r b) :
    (stillSoft offer own K r ∧ own r b) ∨
    ∃ i ∈ K, stillSoft offer own (K \ {i}) r ∧ b = (offer i).satisfies ∧
      (((offer i).left.sendsFalse r ∧ (offer i).right.falseAlready r) ∨
        ((offer i).right.sendsFalse r ∧ (offer i).left.falseAlready r)) := by
  rcases h.2 with hs | ⟨i,hi,hr⟩
  · exact Or.inl ⟨h.1,hs⟩
  · exact Or.inr ⟨i,hi,stillSoft_remove offer own Set.sdiff_subset r h.1,hr.1,hr.2⟩

end LocalRootClock
#print axioms LocalClauseClock.relay_no_initial_hit
#print axioms LocalRootClock.stillSoft_remove
#print axioms LocalRootClock.same_history_last_request
end Response.SATModel.EnergyBridge
