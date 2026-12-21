module

public import Response.ERLower.HeadMoments
public import ERNoiseDeck
@[expose] public section

/-! The common noise is sampled in the original oriented alphabet.
Folding to a reversal class happens only inside the fixed deck. -/
noncomputable section
namespace Response.ERLower.Noise
open Equiv Finset Response.ER Response.ER.Profile Response.ER.Probe Response.SATGraph Pairing
open Response.Observation
open scoped Classical

variable {A S X : Type} [Fintype A] [Fintype S] [Fintype X] {m h : ℕ} {rev : A → A}

omit [Fintype A] in
theorem count_vector (r : Fin m → A) :
    singleCounts r = vector (List.ofFn r) := by
  funext a
  simp only [singleCounts,Fintype.card_subtype,card_filter,vector,List.map_ofFn,List.sum_ofFn,
    Finset.sum_apply,Function.comp_apply,Observation.unit]

omit [Fintype A] in
theorem count_pair (r : Fin m → A) (s : Fin h → A) :
    singleCounts (Sum.elim r s) = vector (List.ofFn r) + vector (List.ofFn s) := by
  rw [← count_vector,← count_vector]
  funext a
  simp only [singleCounts,Fintype.card_subtype,card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
  rfl

theorem iid_centre (p : Probe.Law A) (a : A) :
    centre (iid p (Fin h)) (fun s => List.ofFn s) a = h * p.w a := by
  unfold centre
  simp only [← count_vector,singleCounts,Fintype.card_subtype,card_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have at_slot (i : Fin h) :
      avg (iid p (Fin h)) (fun s => if s i = a then 1 else 0) = p.w a := by
    rw [refresh _ i]
    simp only [Function.update_self,avg_const]
    simp [avg]
  rw [avg_finset_sum']
  simp [at_slot]

theorem pair_avg (p : Probe.Law A) (f : (Fin m ⊕ Fin h → A) → ℝ) :
    avg (iid p (Fin m ⊕ Fin h)) f =
      avg (iid p (Fin h)) (fun s => avg (iid p (Fin m)) (fun r => f (Sum.elim r s))) := by
  let e : (Fin m → A) × (Fin h → A) ≃ (Fin m ⊕ Fin h → A) := Equiv.sumArrowEquivProdArrow _ _ _ |>.symm
  rw [avg,← Equiv.sum_comp e,Fintype.sum_prod_type,Probe.swap]
  unfold avg
  apply sum_congr rfl
  intro r _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  change (∏ j, p.w (Sum.elim r s j)) * f (Sum.elim r s) = _
  rw [Fintype.prod_sum_type,mul_assoc]
  rfl

variable (hr : Function.Involutive rev) (w : S → A)

theorem walk_read (p : Probe.Law A) (s : Fin h → A) (f : Graph S → ℝ) :
    avg (iid p (Fin m)) (fun r => read hr w f (singleCounts (Sum.elim r s))) =
      smooth p m (read hr w f) (vector (List.ofFn s)) := by
  simp only [count_pair,smooth]
  exact histogram_walk p m (fun v => read hr w f (v + vector (List.ofFn s)))

theorem common (p : Probe.Law A) (q : Probe.Law X) (s : X → Fin h → A)
    {f : Graph S → ℝ} {c ε : ℝ} (hc : 0 ≤ c) (short : ShortGraph c f)
    (hp : ∀ a, 0 < p.w a) (he : 0 ≤ ε)
    (ht : ∀ a, 4*c / Real.sqrt (((m:ℝ)+1) * p.w a) ≤ ε) :
    avg q (fun x => avg (iid p (Fin m)) (fun r =>
      read hr w f (singleCounts (Sum.elim r (s x))))) ≤
      avg (iid p (Fin m ⊕ Fin h)) (fun t => read hr w f (singleCounts t)) +
        (4*c * (∑ a, |centre q (fun x => List.ofFn (s x)) a - h*p.w a|) + 4*(h:ℝ)^2*ε) := by
  have one : (∑ a, p.w a) ≠ 0 := by rw [p.total]; norm_num
  obtain ⟨o,_,_⟩ := exists_ne_zero_of_sum_ne_zero one
  have cmp := perturbation q (iid p (Fin h)) (fun x => List.ofFn (s x)) (fun t => List.ofFn t)
    (h:=h) (fun x => List.length_ofFn) (fun t => List.length_ofFn) p m (read hr w f) o
    he (read_delta hr w hc short o) hp ht
  simp only [iid_centre] at cmp
  rw [pair_avg]
  simp only [walk_read]
  exact sub_le_iff_le_add'.mp (abs_le.mp cmp).2

#print axioms common
end Response.ERLower.Noise
