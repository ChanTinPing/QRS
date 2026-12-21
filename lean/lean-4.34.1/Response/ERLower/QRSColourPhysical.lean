module

public import Response.ERLower.QRSColourInsert
public import Response.ERLower.StarPosterior
@[expose] public section

/-! The abstract insertion is applied to the existing physical missing
colour process. The prior and revealed lists need not coincide. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower.QRSColour
open Response.ER.Channel

private theorem compatibility_live {k : ℕ} (s : State k) :
    compatibility s=live s := by
  by_cases h : s.Nonempty
  · have hn : s.card≠0 := by exact ne_of_gt (card_pos.mpr h)
    simp [compatibility,live,h,hn]
  · have he : s=∅ := not_nonempty_iff_eq_empty.mp h
    simp [he,compatibility,live]

theorem colour_star_factor {k n : ℕ} (p : Letter k) (old : Fin n → Letter k) :
    Channel.Z (p::List.ofFn old) = Channel.Z (List.ofFn old)*
      (1-dot p.p (fun a => normalizedLetter (List.ofFn old) (some a))) := by
  let w := (tensor (fun i => letterLaw (old i))).w
  let M := @physicalMissing k n
  have Z : starMass w M=Channel.Z (List.ofFn old) := by
    unfold starMass w M Channel.Z
    rw [actual_word_eval]
    simp only [avg,compatibility_live]
  have hQ (a : Fin k) : outgoing w M a=normalizedLetter (List.ofFn old) (some a) := by
    unfold outgoing
    rw [Z]
    unfold singleMass w M normalizedLetter rawLetter
    rw [actual_word_eval]
    simp only [avg,uniqueMissing,readLetter,exactOne]
    congr 1
    apply sum_congr rfl
    intro j _
    by_cases h : physicalMissing j={a} <;> simp [h]
  have W : expandedStar w M p.p=Channel.Z (p::List.ofFn old) := by
    unfold expandedStar w M Channel.Z
    rw [E,actual_word_eval]
    simp only [avg,compatibility_live,afterLetter,Channel.step]
    apply sum_congr rfl
    intro x _
    congr 2
    apply sum_congr rfl
    intro a _
    congr; apply Subsingleton.elim
  rw [← W,physical_star_factor w M (fun x => (tensor (fun i => letterLaw (old i))).nonneg x),
    Z]
  all_goals rw [funext hQ]

theorem actual_colour_likelihood {k n : ℕ} (added added0 : Letter k)
    (old old0 : Fin n → Letter k) (q u : ℝ)
    (hu : ∀ a, added0.p a=u)
    (hq : ∀ a, normalizedLetter (List.ofFn old0) (some a)=q) :
    Channel.Z (added::List.ofFn old)/Channel.Z (added0::List.ofFn old0) =
      (Channel.Z (List.ofFn old)/Channel.Z (List.ofFn old0))*
      edgeRatio k u q added.p (fun a => normalizedLetter (List.ofFn old) (some a)) := by
  have e : dot added0.p (fun a => normalizedLetter (List.ofFn old0) (some a))=(k:ℝ)*u*q := by
    unfold dot
    simp_rw [hu,hq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [colour_star_factor added old,colour_star_factor added0 old0,e]
  unfold edgeRatio base
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem weighted_colour_read {k : ℕ} (ps qs : List (Letter k))
    (a : Option (Fin k)) :
    Channel.Z ps/Channel.Z qs*normalizedLetter ps a = rawLetter ps a/Channel.Z qs := by
  by_cases h : Channel.Z ps=0
  · have hh := single_le_sum (f:=rawLetter ps) (fun b _ => raw_letter_nn ps b) (mem_univ a)
    rw [raw_letter_sum,h] at hh
    rw [le_antisymm hh (raw_letter_nn ps a)]
    simp [h]
  · unfold normalizedLetter
    calc
      Channel.Z ps/Channel.Z qs*(rawLetter ps a/Channel.Z ps) =
          (Channel.Z ps*(rawLetter ps a/Channel.Z ps))/Channel.Z qs := by ring
      _ = rawLetter ps a/Channel.Z qs := by rw [mul_div_cancel₀ _ h]

theorem actual_star_normalized_calibrated {k n : ℕ} {X : Type} [Fintype X]
    (m : Fin n → Probe.Law X) (p : Fin n → X → Letter k) (q : Fin n → Letter k)
    (h : ∀ i, meanLetter (m i) (p i)=q i) (a : Option (Fin k)) :
    avg (tensor m) (fun x =>
      Channel.Z (List.ofFn (fun i => p i (x i)))/Channel.Z (List.ofFn q)*
      normalizedLetter (List.ofFn (fun i => p i (x i))) a) = normalizedLetter (List.ofFn q) a := by
  simp_rw [weighted_colour_read]
  have ht := tensor_channel_mean m p (readLetter a)
  simp_rw [h] at ht
  unfold normalizedLetter rawLetter
  simp only [avg,div_eq_mul_inv] at ht ⊢
  simp_rw [←mul_assoc,←Finset.sum_mul]
  rw [ht]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_colour_likelihood
#print axioms Response.ERLower.QRSColour.actual_star_normalized_calibrated