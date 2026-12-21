module

public import Response.SATGraph.SocketCode
public import Response.SATGraph.Cloud
@[expose] public section

/-!
# Pins on the full address space

When the i-th location is on trial, its answers must be those of an
inactive location. Each answer is attached to at most one location.
Thus forgetting the special role, before comparing histogram walks,
costs at most cT/n. This is pointwise in the entire hidden background:
posterior laws need not be stable under a permutation of public words.
-/

open scoped Classical
open Real Finset Response.Observation Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {I J S A C : Type} [Fintype I] [Fintype J] [Fintype S]

theorem append_cost (f : I → Bool) (a b : J → Bool) (c : ℝ) :
    distance id c (Sum.elim f a) (Sum.elim f b) = distance id c a b := by
  unfold distance
  rw [Fintype.sum_sum_type]
  simp only [id_eq,Sum.elim_inl,Sum.elim_inr]
  have z (x : Bool) : Observation.charge c x x = 0 := by simp [Observation.charge]
  simp only [z,sum_const_zero,zero_add]

def Mask (n t : ℕ) (a : Fin n → J → Bool) (b : J → Bool) :=
  ∃ s : Finset J, s.card ≤ t ∧ ∃ owner : J → Fin n, ∀ i j, a i j ≠ b j → j ∈ s ∧ owner j = i

variable {n t : ℕ} [NeZero n]

omit [Fintype J] [NeZero n] in
theorem masked (b : J → Bool) (s : Finset J) (owner : J → Fin n) (ht : s.card ≤ t) :
    Mask n t (fun i j => if j ∈ s ∧ owner j = i then false else b j) b := by
  refine ⟨s,ht,owner,fun i j h => ?_⟩
  by_contra! hn
  apply h
  change (if j ∈ s ∧ owner j = i then false else b j) = b j
  split
  · rename_i e
    exact (hn e.1 e.2).elim
  · rfl

theorem mask_cost {a : Fin n → J → Bool} {b : J → Bool}
    (h : Mask n t a b) {c : ℝ} (hc : 0 ≤ c) :
    avg (uniform (Fin n)) (fun i => distance id c (a i) b) ≤ c*t/n := by
  obtain ⟨s,ht,owner,h⟩ := h
  have hl (i : Fin n) (j : J) : Observation.charge c (a i j) (b j) ≤
      if j ∈ s then (if owner j = i then c else 0) else 0 := by
    by_cases e : a i j = b j
    · simp [Observation.charge,e]; split_ifs <;> simp [hc]
    · simp [Observation.charge,e,(h i j e).1,(h i j e).2]
  have hh : ∑ i : Fin n, distance id c (a i) b ≤ s.card*c := by
    unfold distance
    rw [sum_comm]
    have he (j : J) : ∑ i, Observation.charge c (a i j) (b j) ≤ if j ∈ s then c else 0 := by
      apply (sum_le_sum (s:=univ) (fun i _ => hl i j)).trans
      by_cases hx : j ∈ s <;> simp [hx]
    simpa only [id_eq,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      using sum_le_sum (s := univ) (fun j _ => he j)
  simp only [avg,uniform,Fintype.card_fin,← mul_sum]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans ?_
  rw [div_eq_mul_inv,mul_comm _ ((n:ℝ)⁻¹),mul_comm c]
  gcongr

namespace Deck
variable [Fintype A] {rev : A → A} {w : S → A} (D : Deck C S) (h : D.Compatible rev w)
    (a b : J → Bool) (m : Counts C)

theorem switch_bits (c : ℝ) :
    ShortOrder id c (D.output h a m) (D.output h b m) (distance id c a b) := by
  intro F hf
  simp only [output,avg_push]
  rw [← avg_const (uniform (Pairing.Pool rev w (D.deal m h).stock))
    (distance id c a b),← Probe.add]
  apply Probe.mono
  intro P
  rw [← append_cost P.val.incidence]
  exact hf _ _

end Deck

variable {W U : Type} [Fintype W] [Fintype U] [Fintype A] [Fintype C]
    [DecidableEq C] {rev : A → A}
    (D : W → Deck C S) (w : W → S → A) (ok : ∀ z, (D z).Compatible rev (w z))

def layer (j : W → J → Bool) (z : W) (m : Counts C) :=
  (D z).output (ok z) (j z) m

def trial (j : W → Fin n → J → Bool) (picks : W → Fin n → List C) {m : ℕ}
    (s : W × Fin n × (Fin m → C)) :=
  (D s.1).output (ok s.1) (j s.1 s.2.1)
    (vector (List.ofFn s.2.2) + vector (picks s.1 s.2.1))

theorem unmask (τ : Probe.Law W) (p : Probe.Law C) (m : ℕ)
    (j : W → Fin n → J → Bool) (u : W → J → Bool) (picks : W → Fin n → List C)
    {c : ℝ} (hc : 0 ≤ c) (hm : ∀ z, Mask n t (j z) (u z)) :
    ShortOrder id c
      (mix (context (uniform (Fin n)) τ p m) (trial D w ok j picks))
      (mix (context (uniform (Fin n)) τ p m) (cloudy m (layer D w ok u) picks))
      (c*t/n) := by
  let a := fun s : W × Fin n × (Fin m → C) => distance id c (j s.1 s.2.1) (u s.1)
  apply ShortOrder.mono (ShortOrder.random _ _ _ a (fun z _ =>
    (D z.1).switch_bits (ok z.1) _ _ _ c))
  simp only [a,context,avg_joint,avg_const]
  exact (Probe.mono τ (fun z => mask_cost (hm z) hc)).trans_eq (avg_const _ _)

theorem addition_bound {h m : ℕ}
    (τ : Probe.Law W) (p : Probe.Law C)
    (j : W → Fin n → J → Bool) (u : W → J → Bool)
    (rev₂ : Function.Involutive rev) (o : C) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hp : ∀ a, 0 < p.w a) (ht : ∀ a, 4*c / √(((m:ℝ)+1)*p.w a) ≤ ε)
    (q : Probe.Law U) (x : W → Fin n → U) (hx : push τ x = iid q (Fin n))
    (word : U → List C) (hlen : ∀ v, (word v).length = h)
    (hm : ∀ a, centre q word a = h*p.w a)
    (mask : ∀ z, Mask n t (j z) (u z))
    (H : Query (W × Fin n × (Fin m → C))) (R : W × Fin n × (Fin m → C) → Probe.Law (Record S J))
    {a : ℝ}
    (local_step : ∀ z, 0 < (after (context (uniform (Fin n)) τ p m) H).w z →
      ShortOrder id c (R z) (trial D w ok j (fun y i => word (x y i)) z) a) :
    Profile.entropy (mix (after (context (uniform (Fin n)) τ p m) H) R) ≤
      Profile.entropy (mix (context (iid p (Fin h)) τ p m)
        (cloudy m (layer D w ok u) (fun _ v => List.ofFn v))) +
      (a + (1-prob (context (uniform (Fin n)) τ p m) H) * (Fintype.card ((S × S) ⊕ J)*c) +
        c*t/n + (4*c * (Fintype.card C * ((h:ℝ)/√(n:ℝ))) + 4*(h:ℝ)^2*ε)) +
          Fintype.card ((S × S) ⊕ J)*exp (-c) := by
  let r := context (uniform (Fin n)) τ p m
  let L := fun y i => word (x y i)
  let S₁ := trial (m:=m) D w ok j L
  have hs := ShortOrder.random (after r H) R S₁ (fun _ => a) local_step
  rw [avg_const] at hs
  have h₁ := (hs.trans (ShortOrder.restrict r H S₁ hc)).trans
    (unmask D w ok τ p m j u L hc mask)
  have h₂ := macro_cloud τ p m (layer D w ok u) id o he
    (fun z b v => (D z).output_cost (ok z) rev₂ (u z) hc b o v) hp ht q x hx word hlen hm hc
  exact (h₁.trans h₂).weaken hc Function.injective_id

end Response.SATGraph
