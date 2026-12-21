module

public import SATEnergyFixedWindowLiteral
@[expose] public section

/-! An invariant bank test. For each observed window maximize the
expected failure over injective visit names, before drawing the bank.
This finite choice is made among Boolean functions of the bank, not
samplewise, and permits arbitrary chronological order of sibling reads. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 175000
open scoped Classical ENNReal
open Response.ER Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn Schedule RepairClockInput

namespace FixedBank
variable {I : Type} [Fintype I] (μ : Probe.Law I)
def score (q : I → Bool) := Probe.avg μ (fun i => if q i then (1:ℝ) else 0)

theorem best_exists (S : Finset (I → Bool)) :
    ∃ f : I → Bool, (f ∈ S ∨ f = fun _ => false) ∧ ∀ g ∈ S, score μ g ≤ score μ f := by
  by_cases h : S.Nonempty
  · obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image S (score μ) h
    exact ⟨f,Or.inl hf,hmax⟩
  · exact ⟨_,Or.inr rfl,fun g hg => False.elim (h ⟨g,hg⟩)⟩

def best (S : Finset (I → Bool)) := Classical.choose (best_exists μ S)

variable {Y : Type} (δ : UnitInterval) (caps : List ℕ) (L : ℕ)
  (hit : Y → Bool) (a : List (LogEntry (Bool × Y)))
abbrev Bank (caps : List ℕ) (L : ℕ) := FiniteClockBank (Fin (L+1)) caps.length
abbrev genericFin (V : Type) [Fintype V] (L : ℕ) : Fintype (FiniteClockBank V L) := inferInstance
abbrev bankFin (caps : List ℕ) (L : ℕ) : Fintype (Bank caps L) := genericFin (Fin (L+1)) caps.length
attribute [local instance 2500] bankFin
abbrev law (δ : UnitInterval) (caps : List ℕ) (L : ℕ) := finiteClockBankLaw δ (Fin (L+1)) caps.length

def Valid (N : Address → ℕ) : Prop :=
  N [] = 0 ∧ (([] :: a.map (fun p => p.1.1)).map N).Nodup ∧
    ∀ k ∈ ([] :: a.map (fun p => p.1.1)).map N, k ≤ L

theorem valid_ordinal (N : Address → ℕ) (h : Consecutive N 0 ([] :: a.map (fun p => p.1.1)))
    (hl : a.length ≤ L) : Valid L a N := by
  refine ⟨h.head_tail.1,?_,?_⟩
  · unfold Consecutive at h
    rw [h]
    exact List.nodup_range' _
  · intro k hk
    unfold Consecutive at h
    rw [h,List.mem_range',List.length_cons,List.length_map] at hk
    obtain ⟨i,hi,rfl⟩ := hk
    omega

def getHard (S : Finset (ℕ × Option Bool)) (k : ℕ) :=
  if h : ∃ v, (k,v) ∈ S then Classical.choose h else none

def play (P : Finset NamedLiteral) (M : Finset (ℕ × Option Bool)) (z : Bank caps L) : Bool :=
  let W := packetClock P (getHard M) (rowOfAddress id z) (fallbackOfAddress id z)
  decide (W.active 0 ∧ W.clauseFailure caps 0)

def profiles : Finset (Bank caps L → Bool) :=
  Finset.univ.filter (fun g => ∃ N, Valid L a N ∧
    play caps L (edgePacket N a) (markPacket N hit a) = g)

def test (i : Bank caps L) (_ : AtWordPort (Bool × Y)) (l : List (LogEntry (Bool × Y))) : Prop :=
  best (law δ caps L) (profiles caps L hit l) i = true

theorem profiles_perm {u v : List (LogEntry (Bool × Y))} (h : List.Perm u v) :
    profiles caps L hit u = profiles caps L hit v := by
  have hv (N : Address → ℕ) : Valid L u N ↔ Valid L v N := by
    have hp := (List.Perm.cons ([] : Address) (h.map (fun p => p.1.1))).map N
    simp only [Valid,hp.nodup_iff,hp.mem_iff]
  have he (N : Address → ℕ) : edgePacket N u = edgePacket N v := by
    ext x
    exact List.mem_toFinset.trans (((h.map (emit N)).mem_iff).trans List.mem_toFinset.symm)
  have hm (N : Address → ℕ) : markPacket N hit u = markPacket N hit v := by
    ext x
    exact List.mem_toFinset.trans (((h.filterMap (hardEntry N hit)).mem_iff).trans List.mem_toFinset.symm)
  simp only [profiles,hv,he,hm]

theorem test_perm (i : Bank caps L) (p : AtWordPort (Bool × Y))
    ⦃u v⦄ (h : List.Perm u v) : test δ caps L hit i p u ↔ test δ caps L hit i p v := by
  unfold test
  rw [profiles_perm caps L hit h]

theorem best_score (p : AtWordPort (Bool × Y)) :
    Probe.avg (law δ caps L) (fun i => if test δ caps L hit i p a then (1:ℝ) else 0) =
      score (law δ caps L) (best (law δ caps L) (profiles caps L hit a)) := by
  unfold score test
  apply congrArg (Probe.avg _)
  funext i
  split_ifs <;> rfl

theorem play_le (p : AtWordPort (Bool × Y)) (N : Address → ℕ) (h : Valid L a N) :
    score (law δ caps L) (play caps L (edgePacket N a) (markPacket N hit a)) ≤
      Probe.avg (law δ caps L) (fun i => if test δ caps L hit i p a then (1:ℝ) else 0) := by
  rw [best_score]
  exact (Classical.choose_spec (best_exists (law δ caps L) (profiles caps L hit a))).2 _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,N,h,rfl⟩)

theorem test_le (p : AtWordPort (Bool × Y)) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ N, Valid L a N → score (law δ caps L)
      (play caps L (edgePacket N a) (markPacket N hit a)) ≤ b) :
    Probe.avg (law δ caps L) (fun i => if test δ caps L hit i p a then (1:ℝ) else 0) ≤ b := by
  rw [best_score]
  rcases (Classical.choose_spec (best_exists (law δ caps L) (profiles caps L hit a))).1 with he|he
  · obtain ⟨N,hN,he⟩ := (Finset.mem_filter.mp he).2
    exact (congrArg (score (law δ caps L)) he).symm.trans_le (h N hN)
  · change best (law δ caps L) (profiles caps L hit a) = _ at he
    rw [he]
    simp only [score,Bool.false_eq_true,ite_false,Probe.avg_const]
    exact hb

#print axioms play_le
#print axioms test_le
end FixedBank
end Response.SATModel.EnergyBridge.WindowTrace
end
