module

public import SATEnergySharedAssignment
public import Mathlib.Order.FixedPoints
@[expose] public section

/-!
# An actual finite least-closure microbatch schedule

History is fixed before a round. Current emitted requests form a finite
lattice; even opposite requests may both be present. The least fixed point
adds exactly those supported by the round's own labels or by finite
transmission chains. Every completed prior round remains unchanged.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset

theorem firstClock_congr_prefix (L : ℕ) {p q : BinaryRequests}
    (h : ∀ r < L, ∀ b, p r b = q r b) : firstClock L p = firstClock L q := by
  have hh (r : ℕ) (hr : r < L) : HasRequest p r = HasRequest q r := by
    simp only [HasRequest,h r hr]
  by_cases hp : ∃ r, r < L ∧ HasRequest p r
  · obtain ⟨r,hr,hrp⟩ := hp
    have hq : ∃ r, r < L ∧ HasRequest q r := ⟨r,hr,(hh _ hr).mp hrp⟩
    rw [firstClock,dite_eq_left ⟨r,hr,hrp⟩,firstClock,dite_eq_left hq]
    apply le_antisymm
    · have hs := Nat.find_spec hq
      exact Nat.find_min' _ ⟨hs.1,(hh _ hs.1).mpr hs.2⟩
    · have hs := Nat.find_spec (show ∃ r, r < L ∧ HasRequest p r from ⟨r,hr,hrp⟩)
      exact Nat.find_min' _ ⟨hs.1,(hh _ hs.1).mp hs.2⟩
  · have hq : ¬ ∃ r, r < L ∧ HasRequest q r := by
      rintro ⟨r,hr,hqr⟩
      exact hp ⟨r,hr,(hh _ hr).mpr hqr⟩
    simp [firstClock,hp,hq]

theorem clockBit_congr_prefix (L : ℕ) {p q : BinaryRequests}
    (h : ∀ r < L, ∀ b, p r b = q r b) (tie : ℕ → Bool) (fallback : Bool) :
    clockBit L p tie fallback = clockBit L q tie fallback := by
  unfold clockBit
  have hc := firstClock_congr_prefix L h
  rw [hc]
  split_ifs with hr
  · simp only [chooseRequested,h _ hr]
  · rfl

theorem firstClock_cap {r L : ℕ} (hr : r ≤ L) (p : BinaryRequests) :
    firstClock r p = min r (firstClock L p) := by
  by_cases hb : firstClock L p < r
  · rw [min_eq_right hb.le]
    apply le_antisymm (firstClock_le_round hb (firstClock_requests (hb.trans_le hr)))
    have hh : firstClock r p < r :=
      (firstClock_le_round hb (firstClock_requests (hb.trans_le hr))).trans_lt hb
    exact firstClock_le_round (hh.trans_le hr) (firstClock_requests hh)
  · have hb' : r ≤ firstClock L p := le_of_not_gt hb
    rw [min_eq_left hb']
    apply le_antisymm (firstClock_le _ _)
    by_contra! hs
    exact (not_lt_of_ge hb') ((firstClock_le_round (hs.trans_le hr) (firstClock_requests hs)).trans_lt hs)

theorem firstClock_at_iff_unset {r L : ℕ} (hr : r < L) (p : BinaryRequests)
    (hf : p r false) : firstClock L p = r ↔ firstClock r p = r := by
  rw [firstClock_cap hr.le]
  have hh := firstClock_le_round hr (Or.inl hf)
  rw [min_eq_right hh]

theorem clockBit_cap_known {r L : ℕ} (hr : r ≤ L) (p : BinaryRequests)
    (tie : ℕ → Bool) (fallback : Bool) (hp : firstClock r p < r) :
    firstClock L p < r ∧ clockBit L p tie fallback = clockBit r p tie fallback := by
  have hc := firstClock_cap hr p
  have hL : firstClock L p < r := by
    by_contra! hn
    rw [hc, min_eq_left hn] at hp
    exact (lt_irrefl _ hp)
  rw [min_eq_right hL.le] at hc
  exact ⟨hL,by simp [clockBit,hL.trans_le hr,hL,hc]⟩

abbrev CurrentClock (m : ℕ) := Fin m → Fin 3 → Prop

def writeClock {m : ℕ} (p : OutgoingClock m) (r : ℕ) (z : CurrentClock m) :
    OutgoingClock m := fun i j t => if t = r then z i j else p i j t

variable {n m : ℕ} {F : Formula n m}

/-- With the past fixed, only the current negative request at the unique
still-unset *other* soft port depends on current emitted signals. -/
def clockOperator (C : HardCover F) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n)
    (past : OutgoingClock m) (r : ℕ) : CurrentClock m →o CurrentClock m where
  toFun z i j :=
    C.NoHardTrue i ∧ j ∈ C.Soft i ∧
    ∃ k ∈ C.Soft i, k ≠ j ∧
      firstClock r (clauseCavity F self past i k) = r ∧
      clauseCavity F self (writeClock past r z) i k r false ∧
      ∀ h ∈ C.Soft i, h ≠ k → h ≠ j →
        firstClock r (clauseCavity F self past i h) < r ∧
        clockBit r (clauseCavity F self past i h) (clauseTie F tie i h)
          (clauseFallback F fallback i h) = false
  monotone' := by
    intro z z' h i j ht
    rcases ht with ⟨hn,hj,k,hk,hkj,hpast,hnow,hold⟩
    refine ⟨hn,hj,k,hk,hkj,hpast,?_,hold⟩
    rcases hnow with hs | ⟨u,v,hu,hvar,hval,he⟩
    · exact Or.inl hs
    · refine Or.inr ⟨u,v,hu,hvar,hval,?_⟩
      have hz : z u v := by simpa [writeClock] using he
      have hx : z' u v := h u v hz
      simpa [writeClock] using hx

def clockHistory (C : HardCover F) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) : ℕ → OutgoingClock m
  | 0 => fun _ _ _ => False
  | r+1 =>
    let p := clockHistory C self tie fallback r
    writeClock p r (OrderHom.lfp (clockOperator C self tie fallback p r))

theorem clockHistory_progress (C : HardCover F) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) {a b : ℕ} (hab : a ≤ b)
    (i : Fin m) (j : Fin 3) {t : ℕ} (ht : t < a) :
    clockHistory C self tie fallback b i j t = clockHistory C self tie fallback a i j t := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    simp only [clockHistory,writeClock,ne_of_lt (ht.trans_le hab),ite_false,ih]

theorem clockHistory_zero_late (C : HardCover F) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) (a : ℕ)
    (i : Fin m) (j : Fin 3) {t : ℕ} (ht : a ≤ t) :
    ¬ clockHistory C self tie fallback a i j t := by
  induction a with
  | zero => simp [clockHistory]
  | succ a ih =>
    have hn : t ≠ a := by omega
    simpa only [clockHistory,writeClock,hn,ite_false] using ih (Nat.le_trans (Nat.le_succ _) ht)

theorem clauseCavity_congr_round (self : Fin n → BinaryRequests) {p q : OutgoingClock m}
    {r : ℕ} (h : ∀ i j, p i j r = q i j r) (i : Fin m) (j : Fin 3) (b : Bool) :
    clauseCavity F self p i j r b = clauseCavity F self q i j r b := by
  simp only [clauseCavity,frameRequests,variableRequests,h]


/-- Replay the same actual history at the final horizon: the emitted slice
at r is exactly the test-clause update on its physical cavity clocks. -/
theorem clockHistory_clause (C : HardCover F) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) {r L : ℕ} (hr : r < L)
    (i : Fin m) (j : Fin 3) (hi : C.NoHardTrue i) (hj : j ∈ C.Soft i) :
    clockHistory C self tie fallback L i j r ↔
      testClauseExtra (C.Soft i) L (clauseCavity F self
        (clockHistory C self tie fallback L) i) (clauseTie F tie i)
          (clauseFallback F fallback i) j r := by
  let p := clockHistory C self tie fallback r
  let z := OrderHom.lfp (clockOperator C self tie fallback p r)
  let q := clockHistory C self tie fallback L
  have hcur (u : Fin m) (v : Fin 3) :
      q u v r = writeClock p r z u v r :=
    clockHistory_progress C self tie fallback (Nat.succ_le_of_lt hr) u v (Nat.lt_succ_self _)
  have hearly (t : ℕ) (ht : t < r) (k : Fin 3) (b : Bool) :
      clauseCavity F self p i k t b = clauseCavity F self q i k t b :=
    clauseCavity_congr_round self
      (fun u v => (clockHistory_progress C self tie fallback hr.le u v ht).symm) _ _ _
  have has (k : Fin 3) :
      clauseCavity F self (writeClock p r z) i k r false = clauseCavity F self q i k r false :=
    clauseCavity_congr_round self (fun u v => (hcur u v).symm) _ _ _
  have hclock (k : Fin 3) :
      firstClock r (clauseCavity F self p i k) = firstClock r (clauseCavity F self q i k) :=
    firstClock_congr_prefix _ (fun t ht b => hearly t ht k b)
  have hbit (k : Fin 3) :
      clockBit r (clauseCavity F self p i k) (clauseTie F tie i k) (clauseFallback F fallback i k) =
        clockBit r (clauseCavity F self q i k) (clauseTie F tie i k) (clauseFallback F fallback i k) :=
    clockBit_congr_prefix _ (fun t ht b => hearly t ht k b) _ _
  have hedge (k : Fin 3) :
      (firstClock r (clauseCavity F self p i k) = r ∧
        clauseCavity F self (writeClock p r z) i k r false) ↔
      (firstClock L (clauseCavity F self q i k) = r ∧ clauseCavity F self q i k r false) := by
    rw [hclock,has]
    constructor
    · rintro ⟨ht,hs⟩
      exact ⟨(firstClock_at_iff_unset hr _ hs).mpr ht,hs⟩
    · rintro ⟨ht,hs⟩
      exact ⟨(firstClock_at_iff_unset hr _ hs).mp ht,hs⟩
  have hold (k : Fin 3) :
      (firstClock r (clauseCavity F self p i k) < r ∧
        clockBit r (clauseCavity F self p i k) (clauseTie F tie i k)
          (clauseFallback F fallback i k) = false) ↔
      (firstClock L (clauseCavity F self q i k) < r ∧
        clockBit L (clauseCavity F self q i k) (clauseTie F tie i k)
          (clauseFallback F fallback i k) = false) := by
    rw [hclock,hbit]
    constructor
    · rintro ⟨ht,hf⟩
      obtain ⟨hL,he⟩ := clockBit_cap_known hr.le (clauseCavity F self q i k)
        (clauseTie F tie i k) (clauseFallback F fallback i k) ht
      exact ⟨hL,he.trans hf⟩
    · rintro ⟨ht,hf⟩
      have hp : firstClock r (clauseCavity F self q i k) < r := by
        rw [firstClock_cap hr.le, min_eq_right ht.le]
        exact ht
      obtain ⟨_,he⟩ := clockBit_cap_known hr.le (clauseCavity F self q i k)
        (clauseTie F tie i k) (clauseFallback F fallback i k) hp
      exact ⟨hp,he.symm.trans hf⟩
  have hfixed : clockOperator C self tie fallback p r z = z := OrderHom.map_lfp _
  change q i j r ↔ _
  rw [hcur i j]
  change (if r = r then z i j else p i j r) ↔ _
  rw [ite_eq_left rfl]
  rw [← congrFun (congrFun hfixed i) j]
  change (C.NoHardTrue i ∧ j ∈ C.Soft i ∧
    ∃ k ∈ C.Soft i, k ≠ j ∧
      firstClock r (clauseCavity F self p i k) = r ∧
      clauseCavity F self (writeClock p r z) i k r false ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,k,hk,hkj,hprev,hrequest,ha⟩
    obtain ⟨hprev',hrequest'⟩ := (hedge k).mp ⟨hprev,hrequest⟩
    exact ⟨k,hk,hkj,hprev',hrequest',fun k hk hkn hknj => (hold k).mp (ha k hk hkn hknj)⟩
  · rintro ⟨k,hk,hkj,hprev,hrequest,ha⟩
    obtain ⟨hprev',hrequest'⟩ := (hedge k).mpr ⟨hprev,hrequest⟩
    exact ⟨hi,hj,k,hk,hkj,hprev',hrequest',fun k hk hkn hknj => (hold k).mpr (ha k hk hkn hknj)⟩

/-- Superseding the supplied outgoing signal assumption: with out-of-range
proposals disabled, the actually constructed least-closure history pays
only illegal clauses and coincident soft clocks. -/
theorem actualHistory_violations (C : HardCover F) (L : ℕ) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) (bad : Finset (Fin m))
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hdist : ∀ i, i ∉ bad → Function.Injective (fun j => (F i j).1))
    (hself : ∀ x r b, L ≤ r → ¬ self x r b) :
    violations F (physicalClockAssignment C L self (clockHistory C self tie fallback L) tie fallback) ≤
      bad.card + ∑ i : Fin m, (tiePairs (C.Soft i) (cavityClocks L
        (clauseCavity F self (clockHistory C self tie fallback L) i))).card := by
  apply physicalClockAssignment_violations C L self _ tie fallback bad hgood hdist
  intro i _ hi j hj
  funext r
  apply propext
  by_cases hr : r < L
  · exact clockHistory_clause C self tie fallback hr i j hi hj
  · have hlat := clockHistory_zero_late C self tie fallback L i j (le_of_not_gt hr)
    constructor
    · exact fun h => (hlat h).elim
    · rintro ⟨k,_,_,_,hnow,_⟩
      rcases hnow with hs | ⟨u,v,_,_,_,he⟩
      · exact (hself _ _ _ (le_of_not_gt hr) hs).elim
      · exact (clockHistory_zero_late C self tie fallback L u v (le_of_not_gt hr) he).elim


theorem openOpt_le_actualHistory {h : ℕ} (v : Response.SATGraph.Inventory n m)
    (P : Response.SATGraph.OpenGraph (Response.SATGraph.Ports m) h)
    (e : Response.SATGraph.Completions P)
    (C : HardCover (Response.SATGraph.assemble v e.val))
    (L : ℕ) (self : Fin n → BinaryRequests)
    (tie : Fin n → ℕ → Bool) (fallback : Assignment n) (bad : Finset (Fin m))
    (hgood : ∀ i, i ∉ bad → C.Good i)
    (hdist : ∀ i, i ∉ bad → Function.Injective (fun j => (Response.SATGraph.assemble v e.val i j).1))
    (hself : ∀ x r b, L ≤ r → ¬ self x r b) :
    Response.SATGraph.openOpt v P ≤
      bad.card + ∑ i : Fin m, (tiePairs (C.Soft i) (cavityClocks L
        (clauseCavity (Response.SATGraph.assemble v e.val) self
          (clockHistory C self tie fallback L) i))).card := by
  let σ := physicalClockAssignment C L self (clockHistory C self tie fallback L) tie fallback
  exact ((Response.SATGraph.openOpt_le v P σ).trans (visible_le_completed v P e σ)).trans
    (actualHistory_violations C L self tie fallback bad hgood hdist hself)

#print axioms openOpt_le_actualHistory

#print axioms clockHistory_clause
#print axioms actualHistory_violations

#print axioms firstClock_cap
#print axioms clockBit_cap_known
#print axioms clockHistory_progress
#print axioms clockHistory_zero_late
end Response.SATModel.EnergyBridge
