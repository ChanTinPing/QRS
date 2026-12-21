module

public import Response.Regular.Pairings
public import Mathlib.Tactic.Linarith
@[expose] public section

open Equiv
noncomputable section
namespace Response.Regular

variable {I : Type*} [Fintype I] [DecidableEq I]

def endpoints (L : List (I × I)) := L.flatMap fun ab => [ab.1,ab.2]

variable (τ : I → I)

def mate (σ : Perm I) (i : I) := σ (τ (σ.symm i))

def holds (L : List (I × I)) (σ : Perm I) : Prop :=
  ∀ e ∈ L, mate τ σ e.1 = e.2

open scoped Classical in
def pinCount (L : List (I × I)) : ℝ :=
  ∑ σ : Perm I, if holds τ L σ then (1:ℝ) else 0

omit [Fintype I] [DecidableEq I] in
theorem holds_cons (a b : I) (L : List (I × I)) (σ : Perm I) :
    holds τ ((a,b)::L) σ ↔ mate τ σ a = b ∧ holds τ L σ := by
  simp [holds]

omit [Fintype I] [DecidableEq I] in
theorem endpoints_mem {L : List (I × I)} {e : I × I} (he : e ∈ L) :
    e.1 ∈ endpoints L ∧ e.2 ∈ endpoints L := by
  exact ⟨List.mem_flatMap.mpr ⟨e,he,by simp⟩,List.mem_flatMap.mpr ⟨e,he,by simp⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem transport (σ π : Perm I) (i : I) :
    mate τ (π * σ) (π i) = π (mate τ σ i) := by
  simp [mate, show (π * σ).symm = π.symm.trans σ.symm from rfl]

omit [Fintype I] [DecidableEq I] in
theorem transport_pins (σ π : Perm I) (L : List (I × I))
    (fix : ∀ i ∈ endpoints L, π i = i) :
    holds τ L (π*σ) ↔ holds τ L σ := by
  have eq (e : I × I) (he : e ∈ L) :
      mate τ (π*σ) e.1 = e.2 ↔ mate τ σ e.1 = e.2 := by
    have t := transport τ σ π e.1
    rw [fix _ (endpoints_mem he).1] at t
    rw [t]
    exact (show π (mate τ σ e.1) = e.2 ↔ mate τ σ e.1 = e.2 by
      simpa only [fix _ (endpoints_mem he).2] using (π.injective.eq_iff :
        π (mate τ σ e.1) = π e.2 ↔ mate τ σ e.1 = e.2))
  exact ⟨fun h e he => (eq e he).mp (h e he),fun h e he => (eq e he).mpr (h e he)⟩

theorem pin_equiprobable (L : List (I × I)) {a b c : I}
    (ab : a ≠ b) (ac : a ≠ c) (hb : b ∉ endpoints L) (hc : c ∉ endpoints L) :
    pinCount τ ((a,b)::L) = pinCount τ ((a,c)::L) := by
  classical
  let π := swap b c
  have fix (i) (hi : i ∈ endpoints L) : π i = i :=
    swap_apply_of_ne_of_ne (fun e => hb (e ▸ hi)) (fun e => hc (e ▸ hi))
  unfold pinCount
  rw [← Equiv.sum_comp (Equiv.mulLeft π) (fun σ => if holds τ ((a,c)::L) σ then (1:ℝ) else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  have ma := transport τ σ π a
  rw [show π a = a from swap_apply_of_ne_of_ne ab ac] at ma
  have mb : mate τ (π*σ) a = c ↔ mate τ σ a = b := by
    rw [ma,show c = π b from (swap_apply_left b c).symm]
    exact π.injective.eq_iff
  simp only [Equiv.coe_mulLeft,holds_cons,transport_pins τ σ π L fix,mb]

omit [Fintype I] [DecidableEq I] in
theorem mate_free (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    {L : List (I × I)} {σ : Perm I} (h : holds τ L σ)
    {a : I} (ha : a ∉ endpoints L) :
    mate τ σ a ∉ a :: endpoints L := by
  have step : Function.Involutive (mate τ σ) := by
    intro i
    simp [mate,inv _]
  intro hm
  rcases List.mem_cons.mp hm with eq | mem
  · exact free (σ.symm a) (σ.injective (eq.trans (σ.apply_symm_apply a).symm))
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  have hit := h e he
  rcases hm with eq | eq
  · have t : a = e.2 := (step a).symm.trans ((congrArg (mate τ σ) eq).trans hit)
    exact ha (t.symm ▸ (endpoints_mem he).2)
  · have t := step.injective (eq.trans hit.symm)
    exact ha (t.symm ▸ (endpoints_mem he).1)

omit [Fintype I] [DecidableEq I] in
theorem ep_size (L : List (I × I)) : (endpoints L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons e l ih => simp [endpoints] at *; omega

theorem pin_step (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    {L : List (I × I)} {a b : I} (h : (endpoints ((a,b)::L)).Nodup) :
    pinCount τ L = (Fintype.card I - (2*L.length+1) : ℕ) * pinCount τ ((a,b)::L) := by
  classical
  change (a :: b :: endpoints L).Nodup at h
  simp only [List.nodup_cons,List.mem_cons,not_or] at h
  obtain ⟨⟨ab,ha⟩,hb,hd⟩ := h
  let S := Finset.univ \ (a :: endpoints L).toFinset
  have mem (x : I) : x ∈ S ↔ x ∉ a :: endpoints L := by simp [S]
  have card : S.card = Fintype.card I - (2*L.length+1) := by
    have nd := List.nodup_cons.mpr ⟨ha,hd⟩
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      List.toFinset_card_of_nodup nd,List.length_cons,ep_size]
  calc
    _ = ∑ c ∈ S, pinCount τ ((a,c)::L) := by
      unfold pinCount
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases ok : holds τ L σ
      · have hmem := (mem _).mpr (mate_free τ inv free ok ha)
        simp [holds_cons,ok,Finset.sum_ite_eq,hmem]
      · simp [holds_cons,ok]
    _ = _ := by
      rw [← card,← nsmul_eq_mul,← Finset.sum_const]
      apply Finset.sum_congr rfl
      intro c hc
      have m := (mem c).mp hc
      simp only [List.mem_cons,not_or] at m
      exact pin_equiprobable τ L (Ne.symm m.1) ab m.2 hb

/-- Probability of any prescribed family of disjoint socket pairs under
the uniform random ordering. The index starts at zero. -/
theorem pin_probability (inv : Function.Involutive τ) (free : ∀ i, τ i ≠ i)
    (L : List (I × I)) (h : (endpoints L).Nodup) :
    pinCount τ L / (Fintype.card (Perm I) : ℝ) =
      ∏ i ∈ Finset.range L.length, ((Fintype.card I : ℝ) - (2*i+1))⁻¹ := by
  classical
  induction L with
  | nil =>
    have nonzero : (Fintype.card (Perm I) : ℝ) ≠ 0 := by positivity
    simp [pinCount,holds,nonzero]
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    have eq := pin_step τ inv free h
    have le := Finset.card_le_univ (endpoints ((a,b)::l)).toFinset
    rw [List.toFinset_card_of_nodup h,ep_size,List.length_cons] at le
    have lower : 2*l.length+1 < Fintype.card I := by omega
    have le' : 0 < (Fintype.card I : ℝ) - (2*l.length+1) := by
      exact sub_pos.mpr (by exact_mod_cast lower)
    rw [Nat.cast_sub lower.le,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
      Nat.cast_ofNat] at eq
    have hd : (endpoints l).Nodup :=
      (List.nodup_cons.mp (List.nodup_cons.mp
        (show (a :: b :: endpoints l).Nodup from h)).2).2
    rw [List.length_cons,Finset.prod_range_succ,← ih hd,eq]
    field_simp

end Response.Regular
