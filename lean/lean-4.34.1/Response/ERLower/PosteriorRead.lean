module

public import Response.ERLower.LowNumerator
public import Response.ERLower.MissingState
@[expose] public section

/-! The unnormalized, normalized and tilted views of the same missing-set
query. Total zero is treated as zero physical weight throughout. -/
open Finset Real Response.ER
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {k : ℕ}

def readLetter {k : ℕ} : Option (Fin k) → State k → ℝ
  | none => many
  | some a => exactOne a

theorem read_letter_nn (a : Option (Fin k)) (s : State k) : 0 ≤ readLetter a s := by
  cases a <;> simp only [readLetter,many,exactOne] <;> split <;> norm_num

theorem read_letter_sum (s : State k) : (∑ a,readLetter a s) = live s := by
  classical
  rw [Fintype.sum_option]
  rcases (show s.card=0 ∨ s.card=1 ∨ 2≤s.card by omega) with h|h|h
  · have hs : s = ∅ := card_eq_zero.mp h
    subst s
    simp [readLetter,exactOne,many,live]
  · obtain ⟨c,hc⟩ := card_eq_one.mp h
    subst s
    norm_num [readLetter,exactOne,many,live]
  · have e (a : Fin k) : s≠{a} := fun t => by simp [t] at h
    simp [readLetter,exactOne,many,live,e,h,show s.card≠0 by omega]

def rawLetter (ps : List (Letter k)) (a : Option (Fin k)) :=
  E ps (readLetter a)

theorem raw_letter_nn (ps : List (Letter k)) (a : Option (Fin k)) : 0 ≤ rawLetter ps a :=
  Channel.nn _ (read_letter_nn a)

theorem raw_letter_sum (ps : List (Letter k)) : ∑ a,rawLetter ps a = Channel.Z ps := by
  unfold rawLetter Channel.Z
  rw [← E_general_finite]
  simp_rw [read_letter_sum]
where
  E_general_finite {X : Type} [Fintype X] (ps : List (Letter k)) (f : X → State k → ℝ) :
      E ps (fun s => ∑ a,f a s) = ∑ a,E ps (f a) := by
    classical
    have h (B : Finset X) : E ps (fun s => ∑ a ∈ B,f a s) = ∑ a ∈ B,E ps (f a) := by
      induction B using Finset.induction_on with
      | empty => simp [Channel.const]
      | @insert a B ha ih =>
        simp only [sum_insert ha,← ih]
        simpa using Channel.linear ps 1 1 (f a) (fun s => ∑ b ∈ B,f b s)
    exact h univ

theorem channel_z_mem (ps : List (Letter k)) : Channel.Z ps ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Channel.nn ps (fun s => by unfold live; split <;> norm_num),?_⟩
  exact (Channel.mono ps (g:=fun _ => 1) (fun s => by unfold live; split <;> norm_num)).trans_eq
    (Channel.const ps 1)

def normalizedLetter (ps : List (Letter k)) (a : Option (Fin k)) :=
  rawLetter ps a / Channel.Z ps

theorem normalized_letter_nn (ps : List (Letter k)) (a : Option (Fin k)) :
    0 ≤ normalizedLetter ps a := div_nonneg (raw_letter_nn ps a) (channel_z_mem ps).1

theorem normalized_sum_le (ps : List (Letter k)) : ∑ a,normalizedLetter ps a ≤ 1 := by
  unfold normalizedLetter
  rw [← sum_div,raw_letter_sum]
  by_cases h : Channel.Z ps=0 <;> simp [h]

theorem normalized_sq_le (ps : List (Letter k)) : ∑ a,(normalizedLetter ps a)^2 ≤ 1 := by
  refine (sum_le_sum (fun a _ => ?_)).trans (normalized_sum_le ps)
  have h : normalizedLetter ps a ≤ 1 :=
    (single_le_sum (f:=normalizedLetter ps) (fun b _ => normalized_letter_nn ps b) (mem_univ a)).trans
      (normalized_sum_le ps)
  nlinarith only [mul_nonneg (normalized_letter_nn ps a) (sub_nonneg.mpr h)]

theorem normalized_distance_le (ps qs : List (Letter k)) :
    ∑ a,(normalizedLetter ps a-normalizedLetter qs a)^2 ≤ 2 := by
  calc
    _ ≤ ∑ a,((normalizedLetter ps a)^2+(normalizedLetter qs a)^2) :=
      sum_le_sum (fun a _ => by
        nlinarith only [mul_nonneg (normalized_letter_nn ps a) (normalized_letter_nn qs a)])
    _ ≤ _ := by rw [sum_add_distrib]; linarith [normalized_sq_le ps,normalized_sq_le qs]

def numerator (ps qs : List (Letter k)) (a : Option (Fin k)) :=
  rawLetter ps a - normalizedLetter qs a * Channel.Z ps

def tiltedSquare (ps qs : List (Letter k)) :=
  Channel.Z ps / Channel.Z qs * ∑ a,(normalizedLetter ps a-normalizedLetter qs a)^2

theorem tilted_numerator (ps qs : List (Letter k)) (hq : 0 < Channel.Z qs) :
    tiltedSquare ps qs = (∑ a,(numerator ps qs a)^2)/(Channel.Z ps*Channel.Z qs) := by
  by_cases hp : Channel.Z ps=0
  · simp [tiltedSquare,hp]
  unfold tiltedSquare normalizedLetter numerator
  rw [Finset.sum_div,Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  unfold normalizedLetter
  field_simp

theorem tilted_sector_le (ps qs : List (Letter k)) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hp : u ≤ Channel.Z ps) (hq : v ≤ Channel.Z qs) :
    tiltedSquare ps qs ≤ (∑ a,(numerator ps qs a)^2)/(u*v) := by
  rw [tilted_numerator _ _ (hv.trans_le hq)]
  exact div_le_div_of_nonneg_left (sum_nonneg (fun a _ => sq_nonneg _)) (mul_pos hu hv)
    (mul_le_mul hp hq hv.le (hu.le.trans hp))

theorem tilted_all_le (ps qs : List (Letter k)) (hq : 0 < Channel.Z qs) :
    tiltedSquare ps qs ≤ 2 / Channel.Z qs := by
  unfold tiltedSquare
  refine (mul_le_mul_of_nonneg_left (normalized_distance_le ps qs)
    (div_nonneg (channel_z_mem ps).1 hq.le)).trans ?_
  have hh := div_le_div_of_nonneg_right (channel_z_mem ps).2 hq.le
  change Channel.Z ps / Channel.Z qs * 2 ≤ 2 / Channel.Z qs
  exact (mul_le_mul_of_nonneg_right hh (by norm_num)).trans_eq (by ring)

theorem numerator_delta (ps qs rs : List (Letter k)) :
    (∑ a,(numerator ps rs a-numerator qs rs a)^2) ≤
      2*(∑ a,(rawLetter ps a-rawLetter qs a)^2)+
      2*(∑ a,(normalizedLetter rs a)^2)*(Channel.Z ps-Channel.Z qs)^2 := by
  have h (a : Option (Fin k)) :
      (numerator ps rs a-numerator qs rs a)^2 ≤
        2*(rawLetter ps a-rawLetter qs a)^2+
        (2*(Channel.Z ps-Channel.Z qs)^2)*(normalizedLetter rs a)^2 := by
    have h := sq_nonneg ((rawLetter ps a-rawLetter qs a)+
      normalizedLetter rs a*(Channel.Z ps-Channel.Z qs))
    unfold numerator
    nlinarith only [h]
  apply (sum_le_sum (fun a _ => h a)).trans_eq
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  ring

end Response.ERLower

#print axioms Response.ERLower.tilted_numerator
#print axioms Response.ERLower.numerator_delta
