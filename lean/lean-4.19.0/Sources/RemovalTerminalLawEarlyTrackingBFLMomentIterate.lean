module

public import RemovalTerminalLawEarlyTrackingBFLMomentLaw
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

noncomputable def rootedAttachWeight {I H : Type*} [DecidableEq H]
    (A : Finset I) (S : I→Finset H) (p : ℝ) : ℕ→Finset H→ℝ
  | 0,_ => 1
  | j+1,W => ∑ f∈A,p^(S f \ W).card * rootedAttachWeight A S p j (W∪S f)

theorem rootedAttachWeight_nonneg {I H : Type*} [DecidableEq H]
    (A : Finset I) (S : I→Finset H) (p : ℝ) (hp : 0≤p) (k : ℕ) (W : Finset H) :
    0≤rootedAttachWeight A S p k W := by
  induction k generalizing W with
  | zero => simp [rootedAttachWeight]
  | succ k ih =>
    rw [rootedAttachWeight]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (pow_nonneg hp _) (ih _)

theorem rootedAttachWeight_iterate {I L H : Type*} [DecidableEq L] [DecidableEq H]
    (A : Finset I) (S : I→Finset H) (labels : I→Finset L)
    (p B : ℝ) (hp : 0≤p) (hB : 0≤B) (valid : Finset L→Finset H→Prop)
    (K h : ℕ) (hcard : ∀ f∈A,(labels f).card≤h)
    (hvalid : ∀ U W f,valid U W → f∈A → valid (U∪labels f) (W∪S f))
    (hstep : ∀ U W,valid U W → U.card≤K → (∑ f∈A,p^(S f \ W).card)≤B)
    (k : ℕ) (U : Finset L) (W : Finset H) (hU : U.card+k*h≤K) (hW : valid U W) :
    rootedAttachWeight A S p k W≤B^k := by
  induction k generalizing U W with
  | zero => simp [rootedAttachWeight]
  | succ k ih =>
    rw [rootedAttachWeight,pow_succ]
    calc
      _ ≤ ∑ f∈A,p^(S f \ W).card * B^k := by
        apply Finset.sum_le_sum
        intro f hf
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp _)
        have hc := (Finset.card_union_le U (labels f)).trans
          (Nat.add_le_add_left (hcard f hf) _)
        exact ih (U∪labels f) (W∪S f) (by rw [Nat.succ_mul] at hU; omega)
          (hvalid U W f hW hf)
      _ = (∑ f∈A,p^(S f \ W).card)*B^k := (Finset.sum_mul ..).symm
      _ ≤ B*B^k := mul_le_mul_of_nonneg_right (hstep U W hW (by omega)) (pow_nonneg hB _)
      _ = _ := mul_comm _ _

noncomputable def guardedSeedMomentSum {I : Type*} (A : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph) : ℕ→Finset Edge→ℝ
  | 0,W => guardedSeedSurvival T W good n i g
  | k+1,W => ∑ f∈A,guardedSeedMomentSum A S T good n i g k (W∪S f)

theorem guardedSeedMomentSum_spread {I : Type*} (A : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph)
    (p C : ℝ) (_hp : 0≤p) (M h : ℕ) (hA : ∀ f∈A,(S f).card≤h)
    (hspread : ∀ W : Finset Edge,W.card≤M → guardedSeedSurvival T W good n i g≤C*p^W.card)
    (k : ℕ) (W : Finset Edge) (hc : W.card+k*h≤M) :
    guardedSeedMomentSum A S T good n i g k W≤C*p^W.card*rootedAttachWeight A S p k W := by
  induction k generalizing W with
  | zero => simpa [guardedSeedMomentSum,rootedAttachWeight] using hspread W (by omega)
  | succ k ih =>
    rw [guardedSeedMomentSum,rootedAttachWeight,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have heq : (W∪S f).card=W.card+(S f \ W).card := by
      have h₁ := Finset.card_union_add_card_inter W (S f)
      have h₂ := Finset.card_sdiff_add_card_inter (S f) W
      rw [Finset.inter_comm] at h₂
      omega
    have hh := Finset.card_union_le W (S f)
    have hh' := hA f hf
    apply (ih (W∪S f) (by rw [Nat.succ_mul] at hc; omega)).trans_eq
    rw [heq,pow_add]
    ring

theorem hostSeedIndicator_union (F W : Finset Edge) (g : Graph) :
    hostSeedIndicator (F∪W) g=hostSeedIndicator F g*hostSeedIndicator W g := by
  have he : (∀ e∈F∪W,e∈g) ↔ (∀ e∈F,e∈g) ∧ (∀ e∈W,e∈g) := by
    constructor
    · intro H
      exact ⟨fun e he => H e (Finset.mem_union_left _ he),
        fun e he => H e (Finset.mem_union_right _ he)⟩
    · intro H e he
      rcases Finset.mem_union.mp he with h|h
      · exact H.1 e h
      · exact H.2 e h
  by_cases hF : ∀ e∈F,e∈g
  · by_cases hW : ∀ e∈W,e∈g
    · rw [hostSeedIndicator,ite_eq_left (he.mpr ⟨hF,hW⟩),hostSeedIndicator,ite_eq_left hF,
        hostSeedIndicator,ite_eq_left hW,mul_one]
    · rw [hostSeedIndicator,ite_eq_right (fun H => hW (he.mp H).2),
        hostSeedIndicator,ite_eq_left hF,hostSeedIndicator,ite_eq_right hW,mul_zero]
  · rw [hostSeedIndicator,ite_eq_right (fun H => hF (he.mp H).1),
      hostSeedIndicator,ite_eq_right hF,zero_mul]

theorem hostSeedIndicator_sum_live {I : Type*} (A : Finset I) (S : I→Finset Edge) (g : Graph) :
    (∑ f∈A,hostSeedIndicator (S f) g)=rootedExtCount A S g := by
  unfold hostSeedIndicator rootedExtCount liveRootedExtensions
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem guardedSeedMomentSum_eq_host_moment {I : Type*} (A : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph)
    (k : ℕ) (W : Finset Edge) :
    guardedSeedMomentSum A S T good n i g k W=
      guardedHostMean T good (fun g => hostSeedIndicator W g*(rootedExtCount A S g)^k) n i g := by
  induction k generalizing W with
  | zero => simpa [guardedSeedMomentSum] using (guardedHostMean_seed T good W n i g).symm
  | succ k ih =>
    rw [guardedSeedMomentSum]
    simp_rw [ih]
    rw [←guardedHostMean_finite_sum]
    congr 1
    funext g
    simp_rw [hostSeedIndicator_union,mul_assoc]
    rw [←Finset.mul_sum,←Finset.sum_mul,hostSeedIndicator_sum_live,pow_succ]
    ring

theorem guardedSeedMomentSum_empty {I : Type*} (A : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph) (k : ℕ) :
    guardedSeedMomentSum A S T good n i g k ∅=
      guardedHostMean T good (fun g => (rootedExtCount A S g)^k) n i g := by
  rw [guardedSeedMomentSum_eq_host_moment]
  congr 1
  funext g
  simp [hostSeedIndicator]

theorem guardedSeedMomentSum_from_valid_spread {I : Type*} (A : Finset I) (S : I→Finset Edge)
    (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph)
    (p C : ℝ) (M h : ℕ) (hA : ∀ f∈A,(S f).card≤h)
    (valid : Finset Edge→Prop) (hvalid : ∀ W,valid W→∀ f∈A,valid (W∪S f))
    (hspread : ∀ W : Finset Edge,W.card≤M → valid W → guardedSeedSurvival T W good n i g≤C*p^W.card)
    (k : ℕ) (W : Finset Edge) (hc : W.card+k*h≤M) (hv : valid W) :
    guardedSeedMomentSum A S T good n i g k W≤C*p^W.card*rootedAttachWeight A S p k W := by
  induction k generalizing W with
  | zero => simpa [guardedSeedMomentSum,rootedAttachWeight] using hspread W (by omega) hv
  | succ k ih =>
    rw [guardedSeedMomentSum,rootedAttachWeight,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f hf
    have heq : (W∪S f).card=W.card+(S f \ W).card := by
      have h₁ := Finset.card_union_add_card_inter W (S f)
      have h₂ := Finset.card_sdiff_add_card_inter (S f) W
      rw [Finset.inter_comm] at h₂
      omega
    have hh := Finset.card_union_le W (S f)
    have hh' := hA f hf
    apply (ih (W∪S f) (by rw [Nat.succ_mul] at hc; omega) (hvalid W hv f hf)).trans_eq
    rw [heq,pow_add]
    ring

end JSP960.RemovalTerminalLaw
