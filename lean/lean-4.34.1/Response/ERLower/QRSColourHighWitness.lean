module

public import Response.ERLower.QRSColourAnchor
@[expose] public section

/-! High-information branch: a residual alternative requires a genuine
old input which witnesses another colour. This is the local estimate
used before any degree distribution or asymptotics are invoked. -/
open scoped Classical BigOperators
open Finset Real Response.ER Response.ER.Channel
noncomputable section
namespace Response.ERLower.QRSColour

theorem marked_prod_gap {I : Type} [DecidableEq I] (s : Finset I) (f g : I → ℝ)
    (h0 : ∀ i,0≤g i) (hfg : ∀ i,g i≤f i) :
    (∏ i∈s,f i)-(∏ i∈s,g i) ≤
      ∑ i∈s,(f i-g i)*(∏ j∈s.erase i,f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,erase_insert ha]
    have hw (i : I) (hi : i∈s) : (insert a s).erase i=insert a (s.erase i) := by
      have hne : i≠a := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne hne.symm]
    have hsum :
        (∑ i∈s,(f i-g i)*(∏ j∈(insert a s).erase i,f j)) =
        f a*(∑ i∈s,(f i-g i)*(∏ j∈s.erase i,f j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [hw i hi,prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [hsum]
    have H : 0≤∑ i∈s,(f i-g i)*(∏ j∈s.erase i,f j) :=
      sum_nonneg (fun i _ => mul_nonneg (sub_nonneg.mpr (hfg i))
        (prod_nonneg (fun j _ => (h0 j).trans (hfg j))))
    have h := (mul_le_mul_of_nonneg_left ih (h0 a)).trans (mul_le_mul_of_nonneg_right (hfg a) H)
    linarith

theorem sqrt_sum_le {I : Type} (s : Finset I) (f : I → ℝ) (hf : ∀ i∈s,0≤f i) :
    √(∑ i∈s,f i) ≤ ∑ i∈s,√(f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    have hFa := hf _ (mem_insert_self _ _)
    have hS : 0≤∑ i∈s,f i := sum_nonneg (fun i hi => hf _ (mem_insert_of_mem hi))
    refine le_trans ?_ (add_le_add_right (ih (fun i hi => hf _ (mem_insert_of_mem hi))) _)
    rw [sqrt_le_left (by positivity)]
    nlinarith [sq_sqrt hFa,sq_sqrt hS,mul_nonneg (sqrt_nonneg (f a)) (sqrt_nonneg (∑ i∈s,f i))]

variable {k : ℕ}

theorem distinct_colour_mass_nonneg (p : Letter k) {a b : Fin k} (hab : a≠b) :
    0≤1-p.p a-p.p b := by
  have h := sum_le_sum_of_subset_of_nonneg (f:=p.p) (s:=({a,b}:Finset (Fin k))) (t:=univ)
    (subset_univ _) (fun j _ _ => p.nn j)
  rw [sum_insert (by simp [hab]),sum_singleton] at h
  linarith [p.sub]

theorem competing_shape_raw (ps : List (Letter k)) {a b : Fin k} (hab : a≠b) :
    rawLetter ps (some a)≤Channel.C ps a b := by
  unfold rawLetter Channel.C
  apply Channel.mono
  intro s
  by_cases h : s={a}
  · simp [readLetter,exactOne,h,Ne.symm hab]
  · simp only [readLetter,exactOne,h,ite_false]
    split <;> norm_num

theorem competing_shape_nn (ps : List (Letter k)) (a b : Fin k) :
    0≤Channel.C ps a b := by
  apply Channel.nn
  intro s
  split <;> norm_num

theorem C_sub_both (ps : List (Letter k)) (a b : Fin k) :
    Channel.C ps a b=Channel.A ps a-Both ps a b := by
  have h (s : State k) :
      (if a∈s ∧ b∉s then (1:ℝ) else 0)=absHit a s-doubleHit a b s := by
    by_cases ha : a∈s <;> by_cases hb : b∈s <;> simp [ha,hb,absHit,doubleHit]
  unfold Channel.C Channel.A Both
  simp_rw [h]
  change E ps (fun s => absHit a s-doubleHit a b s)=E ps (absHit a)-E ps (doubleHit a b)
  simpa only [one_mul,neg_one_mul,←sub_eq_add_neg] using
    Channel.linear ps 1 (-1) (absHit a) (doubleHit a b)

theorem competing_shape_marked {n : ℕ} (p : Fin n → Letter k) {a b : Fin k} (hab : a≠b) :
    Channel.C (List.ofFn p) a b ≤
      ∑ i : Fin n,(p i).p b*(∏ j∈(univ : Finset (Fin n)).erase i,(1-(p j).p a)) := by
  rw [C_sub_both,A_prod,both_prod _ hab]
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def]
  have h := marked_prod_gap (univ : Finset (Fin n))
    (fun i => 1-(p i).p a) (fun i => 1-(p i).p a-(p i).p b)
    (fun i => distinct_colour_mass_nonneg (p i) hab) (fun i => by linarith [(p i).nn b])
  simpa only [sub_sub_cancel] using h

theorem valid_competitor_bound (ps : List (Letter k)) (a : Fin k) :
    Channel.Z ps-rawLetter ps (some a)≤∑ b∈(univ : Finset (Fin k)).erase a,Channel.A ps b := by
  have hr : Channel.Z ps-rawLetter ps (some a)=E ps (fun s=>live s-exactOne a s) := by
    unfold Channel.Z rawLetter
    simpa only [one_mul,neg_one_mul,← sub_eq_add_neg,readLetter] using
      (Channel.linear ps 1 (-1) live (exactOne a)).symm
  rw [hr]
  change E ps (fun s => live s-exactOne a s)≤
    ∑ b∈(univ : Finset (Fin k)).erase a,E ps (absHit b)
  rw [←Channel.sumE]
  apply Channel.mono
  intro s
  by_cases hz : s.card=0
  · have he := card_eq_zero.mp hz
    subst s
    have hne : (∅ : Finset (Fin k)) ≠ {a} := by
      intro h
      have hh : a ∈ (∅ : Finset (Fin k)) := h.symm ▸ mem_singleton_self a
      simpa using hh
    simp [live,exactOne,absHit,hne]
  · by_cases he : s={a}
    · subst s
      simp [live,exactOne,absHit]
    · have hw : ∃ b∈s,b≠a := by
        by_contra h
        push Not at h
        obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
        have ha : a∈s := h b hb ▸ hb
        apply he
        ext x
        simp only [mem_singleton]
        exact ⟨h x,fun e => e ▸ ha⟩
      obtain ⟨b,hb,hba⟩ := hw
      simp only [live,hz,ite_false,exactOne,he,sub_zero]
      have hmem : b∈(univ : Finset (Fin k)).erase a := mem_erase.mpr ⟨hba,mem_univ b⟩
      have H : absHit b s≤∑ j∈(univ : Finset (Fin k)).erase a,absHit j s :=
        single_le_sum (f:=fun j => absHit j s) (fun j _ => by unfold absHit; split <;> norm_num) hmem
      simpa only [absHit,hb,ite_true] using H

theorem high_competition_charge (ps : List (Letter k)) (a : Fin k) :
    √(rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a))) ≤
    ∑ b∈(univ : Finset (Fin k)).erase a,√(Channel.C ps a b*Channel.A ps b) := by
  have hZ := valid_competitor_bound ps a
  have hh : rawLetter ps (some a)*(Channel.Z ps-rawLetter ps (some a)) ≤
      ∑ b∈(univ : Finset (Fin k)).erase a,Channel.C ps a b*Channel.A ps b := by
    refine (mul_le_mul_of_nonneg_left hZ (raw_letter_nn ps _)).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun b hb => mul_le_mul_of_nonneg_right
      (competing_shape_raw ps (Ne.symm (mem_erase.mp hb).1)) (hit_nn ps b))
  exact (sqrt_le_sqrt hh).trans (sqrt_sum_le _ _ (fun b _ =>
    mul_nonneg (competing_shape_nn ps a b) (hit_nn ps b)))


def highMark (p : Letter k) (b : Fin k) := √(p.p b*(1-p.p b))
def highOutside (p : Letter k) (a b : Fin k) := √((1-p.p a)*(1-p.p b))

theorem high_physical_mark {n : ℕ} (p : Fin n → Letter k) {a b : Fin k} (hab : a≠b) :
    √(Channel.C (List.ofFn p) a b*Channel.A (List.ofFn p) b) ≤
      ∑ i : Fin n, highMark (p i) b*(∏ j∈(univ : Finset (Fin n)).erase i,highOutside (p j) a b) := by
  have hh := mul_le_mul_of_nonneg_right (competing_shape_marked p hab) (hit_nn (List.ofFn p) b)
  rw [sum_mul] at hh
  refine (sqrt_le_sqrt hh).trans ((sqrt_sum_le _ _ (fun i _ => ?_)).trans_eq ?_)
  · exact mul_nonneg (mul_nonneg ((p i).nn b)
      (prod_nonneg (fun j _ => sub_nonneg.mpr ((p j).le a)))) (hit_nn _ b)
  · apply sum_congr rfl
    intro i _
    have hp (j : Fin n) (a : Fin k) : 0≤1-(p j).p a := sub_nonneg.mpr ((p j).le a)
    have hA : Channel.A (List.ofFn p) b=
        (1-(p i).p b)*(∏ j∈(univ : Finset (Fin n)).erase i,(1-(p j).p b)) := by
      rw [A_prod,List.map_ofFn,List.prod_ofFn]
      exact (mul_prod_erase univ (fun j : Fin n => 1-(p j).p b) (mem_univ i)).symm
    rw [hA]
    have ht :
        (p i).p b*(∏ j∈(univ : Finset (Fin n)).erase i,(1-(p j).p a))*
          ((1-(p i).p b)*(∏ j∈(univ : Finset (Fin n)).erase i,(1-(p j).p b))) =
        ((p i).p b*(1-(p i).p b))*(∏ j∈(univ : Finset (Fin n)).erase i,
           ((1-(p j).p a)*(1-(p j).p b))) := by
      rw [prod_mul_distrib]
      ring
    rw [ht,sqrt_mul (mul_nonneg ((p i).nn b) (hp i b)),
      sqrt_prod _ (fun j _ => mul_nonneg (hp j a) (hp j b))]
    rfl

theorem high_marked_vertex {n : ℕ} (p : Fin n → Letter k) (a : Fin k) :
    √(rawLetter (List.ofFn p) (some a)*(Channel.Z (List.ofFn p)-rawLetter (List.ofFn p) (some a))) ≤
      ∑ b∈(univ : Finset (Fin k)).erase a,∑ i : Fin n,
        highMark (p i) b*(∏ j∈(univ : Finset (Fin n)).erase i,highOutside (p j) a b) :=
  (high_competition_charge _ a).trans
    (sum_le_sum fun _ hb => high_physical_mark p (Ne.symm (mem_erase.mp hb).1))

open Response.ER.Probe in
theorem iid_mark_expect {X : Type} [Fintype X] (μ : Probe.Law X)
    (f g : X → ℝ) {n : ℕ} (s : Fin (n+1)) :
    avg (iid μ (Fin (n+1))) (fun x => f (x s)*(∏ j∈(univ : Finset (Fin (n+1))).erase s,g (x j))) =
      avg μ f*(avg μ g)^n := by
  let F (j : Fin (n+1)) (x : X) := if j=s then f x else g x
  have h (x : Fin (n+1) → X) :
      f (x s)*(∏ j∈(univ : Finset (Fin (n+1))).erase s,g (x j))=∏ j,F j (x j) := by
    rw [← mul_prod_erase univ _ (mem_univ s)]
    simp only [F,ite_eq_left rfl]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  simp_rw [h]
  rw [iid_prod_expect,←mul_prod_erase univ _ (mem_univ s)]
  have he : (∏ j∈(univ : Finset (Fin (n+1))).erase s,avg μ (F j)) =
      ∏ _ ∈(univ : Finset (Fin (n+1))).erase s,avg μ g := by
    apply prod_congr rfl
    intro j hj
    simp [F,(mem_erase.mp hj).1]
  rw [he,prod_const,card_erase_of_mem (mem_univ s),card_univ,Fintype.card_fin]
  simp [F]

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.competing_shape_marked
#print axioms Response.ERLower.QRSColour.high_competition_charge