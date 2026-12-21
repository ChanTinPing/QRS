module

public import CriticalQueryActualOrdinalScriptCap
@[expose] public section

/-! Good count scripts have a sharper width bound than their absolute
regulator. Only positive interval increments affect width; the root
counter still depends on the negative prefix drift. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section

def ordinalCountListGood {W : ℕ} (cap : ℕ) : List (IntegerAction W)→Prop
  | []=>True
  | a::h=>ordinalCountListGood cap h ∧ ordinalCountActionGood (ordinalFromCounts h) cap a

def ordinalCountNet {W : ℕ} : List (IntegerAction W)→ℝ
  | []=>0
  | none::h=>ordinalCountNet h
  | some k::h=>ordinalCountNet h+(k.val:ℝ)-1

def ordinalCountRestarts {W : ℕ} : List (IntegerAction W)→ℕ
  | []=>0
  | none::h=>ordinalCountRestarts h+1
  | some _::h=>ordinalCountRestarts h

theorem ordinal_count_list_good_of_script {W : ℕ} (cap n : ℕ)
    (h : List (IntegerAction W)) (a : Path (IntegerAction W) n)
    (hP : ordinalCountListGood cap h) (ha : ordinalCountScriptGood cap n h a) :
    ordinalCountListGood cap (finalHistory n h a) := by
  induction n generalizing h with
  | zero => exact hP
  | succ n ih => exact ih (a.1::h) a.2 ⟨hP,ha.1⟩ ha.2

theorem ordinal_count_width_step {W : ℕ} (cap : ℕ) (h : List (IntegerAction W)) (k : Fin (W+3))
    (hGood : ordinalCountActionGood (ordinalFromCounts h) cap (some k)) :
    ((ordinalFromCounts (some k::h)).queue.length:ℝ)=
      (ordinalFromCounts h).queue.length+((k.val:ℝ)-1) := by
  cases hQueue : (ordinalFromCounts h).queue with
  | nil => exact (hGood.1 hQueue).elim
  | cons x xs =>
    simp only [ordinalFromCounts,ordinalStep,hQueue,List.tail_cons,List.length_append,List.length_range',
      List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem ordinal_count_width_identity {W : ℕ} (cap : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood cap h) :
    ((ordinalFromCounts h).queue.length:ℝ)=ordinalCountNet h+ordinalCountRestarts h := by
  induction h with
  | nil => simp [ordinalFromCounts,ordinalCountNet,ordinalCountRestarts]
  | cons a h ih =>
    have hPrev := ih hGood.1
    cases a with
    | none =>
      have hLen : ((ordinalFromCounts h).queue.length:ℝ)=0 := by
        have hh : (ordinalFromCounts h).queue=[] := hGood.2
        simp [hh]
      simp only [ordinalFromCounts,ordinalStep,List.length_singleton,Nat.cast_one,ordinalCountNet,
        ordinalCountRestarts,Nat.cast_add]
      linarith
    | some k =>
      rw [ordinal_count_width_step cap h k hGood.2,hPrev]
      simp only [ordinalCountNet,ordinalCountRestarts]
      ring

theorem ordinal_count_width_last_restart {W : ℕ} (cap : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood cap h) :
    ∃ s : List (IntegerAction W),s<:+h ∧
      ((ordinalFromCounts h).queue.length:ℝ)≤1+(ordinalCountNet h-ordinalCountNet s) := by
  induction h with
  | nil => exact ⟨[],⟨[],rfl⟩,by simp [ordinalFromCounts,ordinalCountNet]⟩
  | cons a h ih =>
    cases a with
    | none =>
      refine ⟨h,List.suffix_cons _ _,?_⟩
      simp [ordinalFromCounts,ordinalStep,ordinalCountNet]
    | some k =>
      obtain ⟨s,hs,he⟩:=ih hGood.1
      refine ⟨s,hs.trans (List.suffix_cons _ _),?_⟩
      rw [ordinal_count_width_step cap h k hGood.2]
      dsimp only [ordinalCountNet]
      linarith

theorem ordinal_count_restart_last_negative_prefix {W : ℕ} (cap : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood cap h) :
    ∃ s : List (IntegerAction W),s<:+h ∧
      (ordinalCountRestarts h:ℝ)≤1-ordinalCountNet s := by
  induction h with
  | nil => exact ⟨[],⟨[],rfl⟩,by simp [ordinalCountRestarts,ordinalCountNet]⟩
  | cons a h ih =>
    cases a with
    | none =>
      have H := ordinal_count_width_identity cap h hGood.1
      have he : (ordinalFromCounts h).queue=[] := hGood.2
      rw [he,List.length_nil,Nat.cast_zero] at H
      refine ⟨h,List.suffix_cons _ _,?_⟩
      simp only [ordinalCountRestarts,Nat.cast_add,Nat.cast_one]
      linarith
    | some k =>
      obtain ⟨s,hs,hS⟩:=ih hGood.1
      exact ⟨s,hs.trans (List.suffix_cons _ _),hS⟩

#print axioms ordinal_count_width_last_restart
#print axioms ordinal_count_restart_last_negative_prefix
end
end JSP960.CriticalQuery.FixedSample
