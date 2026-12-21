module

public import Response.SATGraph.Census
public import Response.SATGraph.Smoothed
@[expose] public section

/-!
# A common physical implementation for every request histogram

A deck gives each request class an ordered list of disjoint socket pairs.
Requesting v a pairs of class a takes an initial segment, truncated at
the physical supply. With o the baseline class, v + e_b and v + e_o thus
differ on at most two undirected edges for every histogram v.
-/

open scoped Classical
open Finset Response.Observation
noncomputable section
namespace Response.SATGraph

variable {S A B : Type}

/-- A fixed ordering of physical endpoints. Slots outside the image are
always holes. There is no sorting of the observed matching. -/
structure Deck (A S : Type) where
  cap : A → ℕ
  slot : (Σ a, Fin (cap a) × Bool) ↪ S

namespace Deck
variable (D : Deck A S)

def atRank (a : A) (i : Fin (D.cap a)) (b : Bool) := D.slot ⟨a,i,b⟩

def paired (v : Counts A) (x y : S) : Prop :=
  ∃ (a : A) (i : Fin (D.cap a)) (b : Bool),
    i.val < v a ∧ D.atRank a i b = x ∧ D.atRank a i (!b) = y

def Compatible (rev : B → B) (w : S → B) : Prop :=
  ∀ a i b, w (D.atRank a i (!b)) = rev (w (D.atRank a i b))

variable {rev : B → B} {w : S → B}

def deal (v : Counts A) (hw : D.Compatible rev w) : Pairing rev w where
  adj := D.paired v
  symm := by
    rintro x y ⟨a,i,b,h,rfl,rfl⟩
    exact ⟨a,i,!b,h,rfl,by simp⟩
  loopless := by
    rintro x ⟨a,i,b,_,hx,hy⟩
    have hc := D.slot.injective (hx.trans hy.symm)
    cases b <;> simp at hc
  unique := by
    rintro x y z ⟨a,i,b,_,rfl,rfl⟩ ⟨a',i',b',_,hx,rfl⟩
    have hc := D.slot.injective hx
    cases hc
    rfl
  typed := by
    rintro x y ⟨a,i,b,_,rfl,rfl⟩
    exact hw a i b

abbrev Used (v : Counts A) := Σ a, Fin (min (D.cap a) (v a)) × Bool

def endpoint (v : Counts A) : D.Used v ↪ S where
  toFun t := D.atRank t.1 ⟨t.2.1.val, lt_of_lt_of_le t.2.1.isLt (min_le_left _ _)⟩ t.2.2
  inj' := by
    rintro ⟨a,i,b⟩ ⟨a',i',b'⟩ h
    have hc := D.slot.injective h
    have ha : a = a' := congrArg Sigma.fst hc
    subst a'
    have e := Sigma.mk.inj_iff.mp hc
    have he := eq_of_heq e.2
    dsimp only at he
    rw [show i = i' from Fin.ext (congrArg (fun z => z.1.val) he), show b = b' from congrArg Prod.snd he]

theorem hole (v : Counts A) (hw : D.Compatible rev w) (x : S) :
    (D.deal v hw).Hole x ↔ x ∉ Set.range (D.endpoint v) := by
  constructor
  · rintro h ⟨⟨a,i,b⟩,rfl⟩
    let j : Fin (D.cap a) := ⟨i.val,lt_of_lt_of_le i.isLt (min_le_left _ _)⟩
    exact h (D.atRank a j (!b)) ⟨a,j,b,lt_of_lt_of_le i.isLt (min_le_right _ _),rfl,rfl⟩
  · rintro h y ⟨a,i,b,hi,rfl,_⟩
    exact h ⟨⟨a,⟨i.val,lt_min i.isLt hi⟩,b⟩,rfl⟩

variable [Fintype A] [Fintype S]

theorem deal_census (v : Counts A) (hw : D.Compatible rev w) (s : B) :
    (D.deal v hw).stock s + Fintype.card {u : D.Used v // w (D.endpoint v u) = s} =
      Fintype.card {x // w x = s} := by
  let F := fun z : (D.deal v hw).Supply s ⊕ {u : D.Used v // w (D.endpoint v u) = s} =>
    (Sum.elim (fun x => (⟨x.val,x.property.1⟩ : {x // w x = s}))
      (fun t => ⟨D.endpoint v t.val,t.property⟩) z)
  have hf : Function.Bijective F := by
    constructor
    · rintro (a|a) (b|b) e <;> have ee := congrArg Subtype.val e <;>
        simp only [F,Sum.elim_inl,Sum.elim_inr] at ee
      · exact congrArg Sum.inl (Subtype.ext ee)
      · exact False.elim ((D.hole v hw _).mp a.property.2 ⟨b.val,ee.symm⟩)
      · exact False.elim ((D.hole v hw _).mp b.property.2 ⟨a.val,ee⟩)
      · exact congrArg Sum.inr (Subtype.ext ((D.endpoint v).injective ee))
    · rintro ⟨x,hx⟩
      by_cases h : x ∈ Set.range (D.endpoint v)
      · obtain ⟨u,rfl⟩ := h
        exact ⟨.inr ⟨u,hx⟩,rfl⟩
      exact ⟨.inl ⟨x,hx,(D.hole v hw x).mpr h⟩,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective F hf), Fintype.card_sum]
  rfl

def view (v : Counts A) (z : S × S) : Bool := decide (D.paired v z.1 z.2)

variable [DecidableEq A]

omit [Fintype A] [Fintype S] in
theorem new_edge (v : Counts A) (a : A) (z : S × S)
    (h : D.view (v + unit a) z ≠ D.view v z) :
    ∃ (i : Fin (D.cap a)) (b : Bool), i.val = v a ∧ z = (D.atRank a i b, D.atRank a i (!b)) := by
  have hsub : D.paired v z.1 z.2 → D.paired (v + unit a) z.1 z.2 := by
    rintro ⟨s,i,b,hi,hx,hy⟩
    exact ⟨s,i,b,lt_of_lt_of_le hi (Nat.le_add_right _ _),hx,hy⟩
  have hn : ¬ D.paired v z.1 z.2 := fun h₀ => h (by simp [view,h₀,hsub h₀])
  have hp : D.paired (v + unit a) z.1 z.2 := by
    by_contra he
    exact h (by simp [view,hn,he])
  obtain ⟨s,i,b,hi,hx,hy⟩ := hp
  have hge : ¬ i.val < v s := fun h₀ => hn ⟨s,i,b,h₀,hx,hy⟩
  have he : a = s := by
    by_contra ht; exact hge (by simpa [unit,ht] using hi)
  subst s
  rw [Pi.add_apply,show unit a a = 1 by simp [unit]] at hi
  exact ⟨i,b,by omega,Prod.ext hx.symm hy.symm⟩

omit [Fintype A] in
theorem raise_cost (v : Counts A) (a : A) {c : ℝ} (hc : 0 ≤ c) :
    distance id c (D.view (v + unit a)) (D.view v) ≤ 2*c := by
  unfold distance
  by_cases ha : v a < D.cap a
  · let i : Fin (D.cap a) := ⟨v a,ha⟩
    let z (b : Bool) := (D.atRank a i b,D.atRank a i (!b))
    have hp (u : S × S) :
        charge c (D.view (v + unit a) u) (D.view v u) ≤
        (if u = z true then c else 0) + (if u = z false then c else 0) := by
      unfold charge
      split
      · split_ifs <;> linarith
      · rename_i h
        obtain ⟨j,b,hj,rfl⟩ := D.new_edge v a u h
        have he : j = i := Fin.ext hj
        subst j
        cases b
        · change c ≤ (if z false = z true then c else 0) + (if z false = z false then c else 0)
          split_ifs <;> first | linarith | contradiction
        · change c ≤ (if z true = z true then c else 0) + (if z true = z false then c else 0)
          split_ifs <;> first | linarith | contradiction
    apply (sum_le_sum (fun u _ => hp u)).trans
    rw [sum_add_distrib]
    simp [two_mul]
  have h (u : S × S) : D.view (v + unit a) u = D.view v u := by
    by_contra hd
    obtain ⟨j,_,hj,_⟩ := D.new_edge v a u hd
    exact ha (hj ▸ j.isLt)
  simp [charge,h,hc]

omit [Fintype A] in
theorem change_cost (v : Counts A) (a o : A) {c : ℝ} (hc : 0 ≤ c) :
    distance id c (D.view (v + unit a)) (D.view (v + unit o)) ≤ 4*c := by
  apply (dist_triangle id hc (D.view v) _ _).trans
  rw [distance_reverse id c (D.view v)]
  linarith [D.raise_cost v a hc,D.raise_cost v o hc]

variable {J W U V : Type} [Fintype J] [Fintype W] [Fintype U] [Fintype V]

/-- Metadata includes globally indexed pins and public types; these
bits are fixed when comparing two request lists on the same deck. -/
def record (b : J → Bool) (v : Counts A) : ((S × S) ⊕ J) → Bool :=
  Sum.elim (D.view v) b

omit [Fintype A] in
theorem record_cost (b : J → Bool) (v : Counts A) (a o : A) {c : ℝ} (hc : 0 ≤ c) :
    distance id c (D.record b (v + unit a)) (D.record b (v + unit o)) ≤ 4*c := by
  unfold distance
  rw [Fintype.sum_sum_type]
  simp only [id_eq,record,Sum.elim_inl,Sum.elim_inr]
  have he (j : J) : charge c (b j) (b j) = 0 := by simp [charge]
  simp only [he,sum_const_zero,add_zero]
  exact D.change_cost v a o hc

open Response.ER Response.ER.Probe Real

/-- Conditional entropy comparison for the actual pairing bit maps;
there is no first-difference hypothesis on the graph sampler. -/
theorem entropy_step (decks : W → Deck A S) (bits : W → J → Bool)
    (τ : Probe.Law W) (p : Probe.Law A) (m : ℕ) (q : Probe.Law U) (q' : Probe.Law V)
    (L : W → U → List A) (R : W → V → List A) {h : ℕ}
    (hl : ∀ w u, (L w u).length = h) (hr : ∀ w v, (R w v).length = h)
    (o : A) {c ε : ℝ} (hc : 0 ≤ c) (he : 0 ≤ ε)
    (hp : ∀ b, 0 < p.w b) (ht : ∀ b, 4*c / √(((m:ℝ)+1)*p.w b) ≤ ε)
    {Q P : Probe.Law (((S × S) ⊕ J) → Bool)} {a b : ℝ}
    (add : Move id c Q (noisyCounts τ p m (fun w => (decks w).record (bits w)) q L) a)
    (target : Move id c (noisyCounts τ p m (fun w => (decks w).record (bits w)) q' R) P b) :
    Profile.entropy Q - Profile.entropy P ≤ 4*c * driftCost τ q q' L R +
      4*(h:ℝ)^2*ε + a + b + Fintype.card ((S × S) ⊕ J) * exp (-c) :=
  smoothed_entropy id c τ p m (fun w => (decks w).record (bits w)) q q' L R
    hl hr o he (fun w i v => (decks w).record_cost (bits w) v i o hc)
    hp ht Function.injective_id hc add target

end Deck
end Response.SATGraph
