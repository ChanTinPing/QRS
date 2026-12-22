module

public import CriticalQueryActualLateCountWidthTail
public import CriticalQueryActualLateJointTailTV
public import CriticalQueryActualLateChronologicalDebtSum
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

/-- The arbitrary extension beyond the terminal index is never read. -/
def finiteCountCalendar {W : ℕ} (n : ℕ) (a : Path (IntegerAction W) n) (j : ℕ) : IntegerAction W :=
  if h : j<n then frozenPathAt n a ⟨j,h⟩ else none

theorem frozen_path_eq_of_pointwise {C : Type*} (n : ℕ) (a b : Path C n)
    (h : ∀ i : Fin n,frozenPathAt n a i=frozenPathAt n b i) : a=b := by
  induction n with
  | zero => cases a; cases b; rfl
  | succ n ih =>
    apply Prod.ext
    · exact h 0
    · apply ih
      intro j
      exact h j.succ

theorem count_calendar_recovers {W : ℕ} (n : ℕ) (a : Path (IntegerAction W) n) :
    chronologicalFixedCounts (finiteCountCalendar n a) n=a := by
  apply frozen_path_eq_of_pointwise
  intro i
  rw [chronological_count_path_at]
  simp only [finiteCountCalendar,dite_eq_left i.isLt]

theorem count_calendar_prefix {W : ℕ} (n j : ℕ) (hj : j≤n) (a : Path (IntegerAction W) n) :
    chronologicalFixedCounts (finiteCountCalendar n a) j=takeTape n j hj a := by
  rw [←count_calendar_recovers n a,chronological_fixed_counts_take,count_calendar_recovers]

theorem literal_layer_width_good_all_flat {W : ℕ} (cap B : ℕ) (h : List (IntegerAction W))
    (hGood : ordinalCountListGood cap h) (hFlat : ∀ s : List (IntegerAction W),s<:+h→(ordinalFromCounts s).queue.length≤B) :
    literalLayerWidthGood B h := by
  induction h with
  | nil => trivial
  | cons a h ih =>
    constructor
    · exact ih hGood.1 (fun s hs=>hFlat s (hs.trans ⟨[a],rfl⟩))
    · rw [(layer_ordinal_matches_flat_on_good cap (a::h) hGood).2.1]
      exact hFlat _ ⟨[],rfl⟩

def boundedCountCalendar {W : ℕ} (k B J : ℕ) (a : Path (IntegerAction W) k) : Prop :=
  (∀ j≤k,literalLayerWidthGood B (finalHistory j [] (chronologicalFixedCounts (finiteCountCalendar k a) j))) ∧
  ordinalCountRestarts (finalHistory k [] a)≤J

theorem reference_bounded_calendar_tail {W : ℕ} (cap r K M B J : ℕ)
    (p : ℝ) (hp : 0<p) (hp1 : p<1) (hK : 0<K) (hW : cap≤W+2) (hBudget : K*(cap+1)≤r)
    (δ t ℓ : ℝ) (hδ : 0≤δ) (ht : 0≤t) (hCrit : |(r:ℝ)*p-1|≤δ)
    (hM : δ≤(M:ℝ)*p) (hℓ : 0≤ℓ) (hℓK : ℓ≤K)
    (hWidth : let Z := intervalThreshold ((cap:ℝ)+1) 1 K ℓ
              let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*cap)
              1+2*Z+(M:ℝ)*δ+(K:ℝ)*E≤B)
    (hRoots : let Z := intervalThreshold ((cap:ℝ)+1) 1 K ℓ
              let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*cap)
              1+Z+(K:ℝ)*(δ+((K*(cap+1):ℕ):ℝ)*p+E)≤J) :
    probability (pathLaw (cappedIntegerReference (W:=W) p hp hp1 cap (literalReferenceRemaining r)) [] K)
      (fun a=>¬boundedCountCalendar K B J a)≤(2*((K:ℝ)+1))*Real.exp (-ℓ) := by
  classical
  let L := cappedIntegerReference (W:=W) p hp hp1 cap (literalReferenceRemaining r)
  let Z := intervalThreshold ((cap:ℝ)+1) 1 K ℓ
  let E := (r:ℝ)*Real.exp ((r:ℝ)*p*(Real.exp t-1)-t*cap)
  let H := fun (a : Path (IntegerAction W) K) (i : Fin (K+1))=>
    finalHistory i.val [] (takeTape K i.val (Nat.le_of_lt_succ i.isLt) a)
  let bad := fun a=>∃ i : Fin (K+1),
      1+2*Z+(M:ℝ)*δ+(K:ℝ)*E < ((ordinalFromCounts (H a i)).queue.length:ℝ) ∨
        1+Z+(K:ℝ)*(δ+((K*(cap+1):ℕ):ℝ)*p+E)<(ordinalCountRestarts (H a i):ℝ)
  have hb := literal_reference_count_width_roots_tail cap r K M p hp hp1 hK hW hBudget δ t ℓ hδ ht hCrit hM hℓ hℓK
  apply (late_probability_supported_mono (pathLaw L [] K) _ bad ?_).trans
  rw [late_probability_eq_eventmass]
  exact hb
  intro a ha hN
  by_contra hBad
  apply hN
  constructor
  · intro j hj
    rw [count_calendar_prefix K j hj a]
    have hjP := actual_late_takeTape_positive L K j hj [] a ha
    apply literal_layer_width_good_all_flat cap
    · exact ordinal_count_list_good_of_script cap j [] (takeTape K j hj a) True.intro
        (literal_reference_good_full_script r cap p hp hp1 j [] (takeTape K j hj a) hjP)
    · intro l hl
      have hl' := hl.trans (actual_late_prefix_history_suffix K j hj [] a)
      obtain ⟨i,hi⟩:=actual_late_suffix_as_prefix K a l hl'
      rw [hi]
      have h0 : ((ordinalFromCounts (H a i)).queue.length:ℝ)≤1+2*Z+(M:ℝ)*δ+(K:ℝ)*E := by
        exact le_of_not_gt (fun hn=>hBad ⟨i,Or.inl hn⟩)
      exact_mod_cast h0.trans hWidth
  · have htape : H a (Fin.last K)=finalHistory K [] a := by
      dsimp [H]
      rw [frozen_take_tape_refl]
    rw [←htape]
    have h0 : (ordinalCountRestarts (H a (Fin.last K)):ℝ)≤1+Z+(K:ℝ)*(δ+((K*(cap+1):ℕ):ℝ)*p+E) := by
      exact le_of_not_gt (fun hn=>hBad ⟨Fin.last K,Or.inr hn⟩)
    exact_mod_cast h0.trans hRoots

#print axioms reference_bounded_calendar_tail
end
end JSP960.CriticalQuery.FixedSample

