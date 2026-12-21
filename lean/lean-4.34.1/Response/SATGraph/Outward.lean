module

public import Response.SATGraph.Marked
@[expose] public section

/-!
# Marked sockets all face outside

A single exchange sends the marked socket to an arbitrary socket of its
colour. If the latter has a partner outside the marks, looplessness says
that the exchange fixes that partner. Even for self-opposite colours, at
most the holes plus one preimage per mark can be bad in a colour class.
-/

open scoped Classical
open Finset Response.Observation Response.ER Response.ER.Probe Response.SATGraph.Shuffle
noncomputable section
namespace Response.SATGraph.Pairing

variable {S A : Type} {rev : A → A} {w : S → A} {k : A → ℕ}

def out (P : Pairing rev w) (v : Finset S) (i : S) : Prop :=
  ∃ j ∉ v, P.adj i j

def outward (v : Finset S) (P : Pairing rev w) : Prop := ∀ i ∈ v, P.out v i

def miss (v : Finset S) (i : S) (P : Pairing rev w) : ℝ := if P.out v i then 0 else 1

theorem shift_out (v : Finset S) (g : Stab w v) (P : Pairing rev w) :
    outward v P ↔ outward v (P.relabel g.val) := by
  constructor
  · intro iout i hi
    obtain ⟨j,hj,a⟩ := iout i hi
    refine ⟨g.val.val j,fun r => hj ?_,?_⟩
    · have e := g.val.val.injective (g.property _ r)
      rwa [← e]
    · have e := (P.relabel_adj g.val i j).mpr a
      rwa [g.property i hi] at e
  · intro iout i hi
    obtain ⟨j,hj,a⟩ := iout i hi
    refine ⟨g.val.val.symm j,fun r => hj ?_,?_⟩
    · rwa [← g.property _ r,Equiv.apply_symm_apply] at r
    · exact (P.relabel_adj g.val i _).mp (by rwa [g.property i hi,Equiv.apply_symm_apply])

theorem exchange_miss (P : Pairing rev w) (v : Finset S) {i j : S} (hi : i ∈ v)
    (h : w j = w i) :
    miss v i (P.relabel (exchange h)) ≤ miss v j P := by
  by_cases he : P.out v j
  · obtain ⟨y,hy,a⟩ := he
    have hb : (P.relabel (exchange h)).out v i := by
      refine ⟨y,hy,?_⟩
      have e := (P.relabel_adj (exchange h) j y).mpr a
      have hyj : y ≠ j := by rintro rfl; exact P.loopless _ a
      have hyi : y ≠ i := fun e => hy (e.symm ▸ hi)
      rwa [show (exchange h).val j = i from Equiv.swap_apply_left _ _,
        show (exchange h).val y = y from Equiv.swap_apply_of_ne_of_ne hyj hyi] at e
    simp only [miss,ite_eq_left hb]
    split <;> norm_num
  · unfold miss
    split_ifs <;> norm_num

variable [Fintype S]

theorem miss_count (P : Pairing rev w) (v : Finset S) (a : A) :
    ∑ j : {j // w j = a}, miss v j.val P ≤ (P.stock a:ℝ) + v.card := by
  have hm (j : {j // w j = a}) :
      miss v j.val P ≤ (if P.Hole j.val then 1 else 0) +
       (if P.mate j.val ∈ v then 1 else 0) := by
    by_cases hj : P.Hole j.val
    · unfold miss; split_ifs <;> norm_num
    by_cases hr : P.mate j.val ∈ v
    · unfold miss; split_ifs <;> norm_num
    have he : P.out v j.val := ⟨P.mate j.val,hr,P.adj_mate hj⟩
    simp [miss,he,hj,hr]
  apply (sum_le_sum (fun j _ => hm j)).trans
  rw [sum_add_distrib]
  apply add_le_add
  · let T := univ.filter fun j : {j // w j = a} => P.Hole j.val
    have hc : T.card ≤ P.stock a := by
      let f : ↥T → P.Supply a := fun x =>
        ⟨x.val.val,x.val.property,(mem_filter.mp x.property).2⟩
      have h : Function.Injective f := fun _ _ e =>
        by
          have he := congrArg Subtype.val e
          exact Subtype.ext (Subtype.ext he)
      simpa only [Fintype.card_coe,stock] using Fintype.card_le_of_injective f h
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using hc
  · let T := univ.filter fun j : {j // w j = a} => P.mate j.val ∈ v
    have hc : T.card ≤ v.card := by
      let f : ↥T → ↥v := fun x => ⟨P.mate x.val.val,(mem_filter.mp x.property).2⟩
      have h : Function.Injective f := fun _ _ e =>
        Subtype.ext (Subtype.ext (P.mate_inj (congrArg Subtype.val e)))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f h
    simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le] using hc

variable [Fintype A] [Nonempty (Pool rev w k)]

theorem miss_budget (hr : Function.Involutive rev) (v : Finset S) {i : S} (hi : i ∈ v) :
    (Fintype.card {j // w j = w i}:ℝ) *
      avg (uniform (Pool rev w k)) (fun P => miss v i P.val) ≤
      (k (w i):ℝ) + v.card := by
  let q := uniform (Pool rev w k)
  have hs (j : {j // w j = w i}) :
      avg q (fun P => miss v i P.val) ≤ avg q (fun P => miss v j.val P.val) := by
    let g : Equiv.Perm (Pool rev w k) := (orbit hr).act (exchange j.property)
    have h := Probe.mono q fun P => P.val.exchange_miss v hi j.property
    refine le_trans (le_of_eq ?_) h
    unfold avg
    symm
    exact Fintype.sum_equiv g _ _ (fun P => rfl)
  have htot := sum_le_sum (s := univ) (fun j _ => hs j)
  rw [sum_const,card_univ,nsmul_eq_mul,← Probe.avg_sum] at htot
  apply htot.trans
  have h₁ (P : Pool rev w k) :
      ∑ j : {j // w j = w i}, miss v j.val P.val ≤ (k (w i):ℝ) + v.card := by
    simpa [P.property] using P.val.miss_count v (w i)
  exact (Probe.mono q h₁).trans_eq (avg_const q _)

theorem outward_error (hr : Function.Involutive rev) (v : Finset S) {r : ℝ}
    (h₁ : ∀ i ∈ v, (k (w i):ℝ) + v.card ≤ Fintype.card {j // w j = w i} * r) :
    avg (uniform (Pool rev w k)) (fun P => if outward v P.val then (0:ℝ) else 1) ≤ v.card * r := by
  have hm (P : Pool rev w k) :
      (if outward v P.val then (0:ℝ) else 1) ≤ ∑ i ∈ v, miss v i P.val := by
    have hn (i : S) (_ : i ∈ v) : 0 ≤ miss v i P.val := by unfold miss; split <;> norm_num
    split
    · exact sum_nonneg hn
    rename_i h
    unfold outward at h
    push Not at h
    obtain ⟨i,hi,hno⟩ := h
    exact le_trans (by simp [miss, hno]) (single_le_sum hn hi)
  apply (Probe.mono _ hm).trans
  rw [Probe.avg_sum]
  refine (sum_le_sum (g := fun _ => r) (fun i hi => ?_)).trans_eq (by simp)
  have : Nonempty {j // w j = w i} := ⟨⟨i,rfl⟩⟩
  have ht : (0:ℝ) < Fintype.card {j // w j = w i} := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left ((miss_budget (k := k) (w := w) hr v hi).trans (h₁ i hi)) ht

theorem outward_cost (hr : Function.Involutive rev) (v : Finset S)
    [Nonempty {P : Pool rev w k // outward v P.val}]
    {r : ℝ} (h₁ : ∀ i ∈ v, (k (w i):ℝ) + v.card ≤ Fintype.card {j // w j = w i} * r)
    {f : Pairing rev w → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ P Q, f P ≤ f Q + distance id c P.incidence Q.incidence) :
    avg (uniform {P : Pool rev w k // outward v P.val}) (fun P => f P.val.val) ≤
      avg (uniform (Pool rev w k)) (fun P => f P.val) + v.card * r * (v.card*(8*c)) := by
  apply (conditioned (k := k) hr v (outward v) (shift_out v) hc hf).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right (outward_error hr v h₁) (by positivity)) _

namespace Fresh
open Fintype Sum
variable {J : Type} [Fintype J] (v : J → A)

def marks (S J : Type) [Fintype J] : Finset (S ⊕ J) :=
  univ.map (Function.Embedding.inr)

omit [Fintype S] in
@[simp] theorem marks_in (j : J) : inr j ∈ marks S J := by
  simp [marks]

omit [Fintype S] in
@[simp] theorem marks_out (i : S) : inl i ∉ marks S J := by
  simp [marks]

omit [Fintype S] in
@[simp] theorem marks_size : (marks S J).card = card J := by simp [marks]

omit [Fintype A] [Fintype S] in
theorem exact_event (P : Pairing rev (Sum.elim w v)) :
    outward (marks S J) P ↔ P.External := by
  constructor
  · intro h j
    obtain ⟨y,hy,e⟩ := h (inr j) (marks_in _)
    cases y with
    | inl i => exact ⟨i,e⟩
    | inr j => exact False.elim (hy (marks_in _))
  · rintro h (x|j) hx
    · exact False.elim (marks_out _ hx)
    obtain ⟨i,hi⟩ := h j
    exact ⟨inl i,marks_out i,hi⟩

def equivAfter :
    After rev w v k ≃ {P : Pool rev (Sum.elim w v) k // outward (marks S J) P.val} where
  toFun P := ⟨⟨P.val,P.property.2⟩,(exact_event _ _).mpr P.property.1⟩
  invFun P := ⟨P.val.val,(exact_event _ _).mp P.property,P.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Nonempty (Pool rev w k)] in
theorem add_cost (hr : Function.Involutive rev)
    [Nonempty (Pool rev w (fun s => demand rev v s + k s))]
    [Nonempty (Pool rev (Sum.elim w v) k)]
    {r : ℝ} (h₁ : ∀ j, (k (v j):ℝ) + card J ≤
      Fintype.card {y // Sum.elim w v y = v j} * r)
    {f : Pairing rev (Sum.elim w v) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ P Q, f P ≤ f Q + distance id c P.incidence Q.incidence) :
    avg (uniform (Pool rev w (fun s => demand rev v s + k s))) (fun P =>
        avg (uniform (Attachment P.val v)) (fun a => f (P.val.attach a hr))) ≤
      avg (uniform (Pool rev (Sum.elim w v) k)) (fun P => f P.val) +
      card J * r * (card J*(8*c)) := by
  have ha : Nonempty (After rev w v k) := by
    obtain ⟨P⟩ := ‹Nonempty (Pool rev w (fun s => demand rev v s + k s))›
    exact ⟨poolEquiv hr w v k ⟨P,Classical.choice (attachable P)⟩⟩
  let e := equivAfter (w := w) (rev := rev) (k := k) v
  have : Nonempty {P : Pool rev (Sum.elim w v) k // outward (marks S J) P.val} :=
    ⟨e (Classical.choice ha)⟩
  refine le_trans (uniform_external hr (fun P : After rev w v k => f P.val)).symm.le ?_
  have he : avg (uniform (After rev w v k)) (fun P => f P.val) =
      avg (uniform {P : Pool rev (Sum.elim w v) k // outward (marks S J) P.val})
        (fun P => f P.val.val) := by
    unfold avg
    refine Fintype.sum_equiv e _ _ (fun P => ?_)
    simp only [uniform,card_congr e]
    rfl
  rw [he]
  have hs (x : S ⊕ J) (hx : x ∈ marks S J) :
      (k (Sum.elim w v x):ℝ) + (marks S J).card ≤
        Fintype.card {y // Sum.elim w v y = Sum.elim w v x} * r := by
    cases x with
    | inl i => exact False.elim (marks_out i hx)
    | inr j =>
      rw [marks_size]
      exact h₁ j
  simpa only [marks_size] using outward_cost hr (marks S J) hs hc hf

end Fresh
end Response.SATGraph.Pairing
