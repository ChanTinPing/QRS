module

public import Response.SATGraph.OpeningStock
@[expose] public section

/-!
# Deletion at the scale of the ambient band

Only the high-probability event on the original sample is used for the
pointwise comparison. On it every required colour is present often
enough to remove the packet even if the packet is adversarial.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Bipartite
open Pairing Response.Observation Response.ERLower

variable {A L R U V J : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V]
    [Fintype J] [Fintype A] {l : L → A} {r : R → A} {v : Counts A}
    {l' : U → A} {r' : V → A} (g : J → Bool × A) (x : Bool × A)
    (e : (((L ⊕ R) ⊕ J) ⊕ Unit) ≃ (U ⊕ V))
    (he : ∀ z, col l' r' (e z) = Sum.elim (Sum.elim (col l r) g) (fun _ : Unit => x) z)
    {N m H : ℕ} {d η δ : ℝ} {p : Probe.Law A}

structure HoleTariff (p : Probe.Law A) (N m H s : ℕ) (d η δ : ℝ) : Prop where
  count : N = m+H
  positive : 0 < H
  le : 0 ≤ δ
  cost : 0 ≤ η
  capacity : ∀ a, 2*d+(2*s+1:ℕ) ≤ H*p.w a
  remove : ∀ a, d+s ≤ m*p.w a
  support : ∀ a, d < N*p.w a
  outside : ∀ a, H*p.w a + 2*d + s ≤ (N*p.w a-d-1)*δ
  ratio : ∀ a, (2*N+H:ℝ)*d ≤ η*(H*(N*p.w a-d))

variable (hl : Band p N d (pile l')) (hr : Band p N d (pile r')) (hv : Band p m d v)

theorem count_side (hl : Band p N d (pile l')) (hr : Band p N d (pile r'))
    (s : Bool × A) : |(pile (col l' r') s:ℝ) - N*p.w s.2| ≤ d := by
  rcases s with ⟨b,a⟩
  cases b
  · rw [pile_false]; exact hl a
  · rw [pile_true]; exact hr a

def markedRest (v : Counts A) (g : J → Bool × A) := v - pile (fun i => (g i).2)

include hl hr hv he in
theorem hole_charge (t : HoleTariff p N m H (Fintype.card J) d η δ)
    (F : Graph (U ⊕ V) → ℝ) (hf : ∀ G, |F G| ≤ 1) :
    |((N:ℝ)/H) * fee flip (col l' r') (tally l' r' v) (fun P =>
        if P.Hole (e (Sum.inr ())) then F P.adj else 0) -
      fee flip (col l r) (tally l r (markedRest v g)) (fun P =>
        P.growing g (fun G => F (Graph.place e (Graph.pin G))))| ≤
      η + 2*(Fintype.card J * δ) := by
  have hN : (N:ℝ)-m = H := by exact sub_eq_of_eq_add (by
    rw [t.count,Nat.cast_add,add_comm])
  have hhi (a) : 2*d+(2*Fintype.card J+1:ℕ) ≤ ((N:ℝ)-m)*p.w a := by
    rw [hN]; exact t.capacity a
  have heq : enlarged (markedRest v g) g = v := by
    funext a
    have hm : Fintype.card J ≤ v a := by
      have hh : (Fintype.card J:ℝ) ≤ v a := by
        linarith only [t.remove a,(abs_le.mp (hv a)).1]
      exact_mod_cast hh
    exact Nat.sub_add_cancel ((pile_bound _ _).trans hm)
  have lower (b : Bool) (a : A) :
      markedRest v g a + Fintype.card J ≤ pile (col l r) (b,a) := by
    have ha := cap_band hl hr hv hhi a
    have hc : cap l' r' a ≤ pile (col l' r') (b,a) := by
      cases b
      · rw [pile_false]; exact min_le_left _ _
      · rw [pile_true]; exact min_le_right _ _
    rw [opening_pile g x e he] at hc
    have h₁ := pile_bound g (b,a)
    have h₂ := pile_bound (fun _ : Unit => x) (b,a)
    rw [Fintype.card_unit] at h₂
    have h₀ : markedRest v g a ≤ v a := Nat.sub_le _ _
    omega
  have h (a) : markedRest v g a + Fintype.card J ≤ cap l r a := by
    change _ ≤ min (pile l a) (pile r a)
    exact le_min (by simpa only [pile_false] using lower false a)
      (by simpa only [pile_true] using lower true a)
  have band (a) : |(tally l' r' v a:ℝ) - H*p.w a.2| ≤ 2*d := by
    rw [← hN]
    exact (tally_band hl hr hv hhi a).2
  have hs (j) : (reserve l r (markedRest v g) g (g j):ℝ) + Fintype.card J ≤
      pile (Sum.elim (col l r) g) (g j) * δ := by
    have span : reserve l r (markedRest v g) g (g j) ≤ tally l' r' v (g j) := by
      have q := congrFun (opening_stock g x e he h) (g j)
      rw [heq] at q
      rw [q]; exact Nat.le_add_right _ _
    have hw : (tally l' r' v (g j):ℝ) + Fintype.card J ≤ (N*p.w (g j).2-d-1)*δ :=
      le_trans (by linarith only [(abs_le.mp (band (g j))).2]) (t.outside (g j).2)
    refine (add_le_add (Nat.cast_le.mpr span) le_rfl).trans (hw.trans ?_)
    apply mul_le_mul_of_nonneg_right _ t.le
    have ht := (abs_le.mp (count_side hl hr (g j))).1
    rw [pile_congr _ _ _ e he,pile_join,Nat.cast_add] at ht
    have he' : (pile (fun _ : Unit => x) (g j):ℝ) ≤ 1 :=
      Nat.cast_le_one.mpr ((pile_bound _ _).trans_eq Fintype.card_unit)
    linarith only [ht,he']
  have hγ : |((N:ℝ)/H) * ((tally l' r' v x:ℝ) / pile (col l' r') x) - 1| ≤ η := by
    let M : ℝ := pile (col l' r') x
    let b : ℝ := tally l' r' v x
    have hb : |b-H*p.w x.2| ≤ 2*d := band x
    have hm : |M-N*p.w x.2| ≤ d := count_side hl hr x
    have hM : N*p.w x.2 - d ≤ M := by linarith only [(abs_le.mp hm).1]
    have hM' := (sub_pos.mpr (t.support x.2)).trans_le hM
    have hH : (0:ℝ)<H := Nat.cast_pos.mpr t.positive
    have hz := mul_pos hH hM'
    change |((N:ℝ)/H)*(b/M)-1| ≤ η
    rw [div_mul_div_comm,div_sub_one hz.ne',abs_div,abs_of_pos hz,div_le_iff₀ hz]
    refine le_trans ?_ ((t.ratio x.2).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM hH.le) t.cost))
    rw [show N*b-H*M = N*(b-H*p.w x.2)-H*(M-N*p.w x.2) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg N),abs_of_pos hH]
    exact (add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left hm hH.le)).trans_eq (by ring)
  have z := opening_bound (η:=η) g x e he h hs ((N:ℝ)/H) (by rw [heq]; exact hγ) F hf
  rwa [heq] at z

end Bipartite

end Response.SATGraph
