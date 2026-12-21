module

public import Response.Zigzag.Residue
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m k : ℕ} {T : Finset (Label n b)} {U : Finset (Label n (b+1))}

def left (T : Finset (Label n b)) (U : Finset (Label n (b+1))) : Block n :=
  (used T ∪ used U)ᶜ

theorem sizes (h : Tilt.narrow n b k) (hm : 20*m*(b+1) ≤ n) (ha : Tilt.allowed m T U) :
    1 ≤ (left T U).card ∧ 1 ≤ k-U.card-T.card ∧
    ((left T U).card:ℝ) = Tilt.X (Tilt.remnant n b U.card) b T.card ∧
    ((k-U.card-T.card:ℕ):ℝ) = Tilt.J ((k:ℝ)-U.card) T.card := by
  have ht := (Nat.mul_le_mul_right (b+1) (Nat.mul_le_mul_left 20 ha.2.2.2.1)).trans hm
  have hs : 20*T.card*b ≤ n := ha.2.1
  have hr : 20*T.card*b ≤ 2*Tilt.remnant n b U.card := by
    unfold Tilt.remnant
    rw [mul_assoc] at hs ht ⊢
    omega
  have hj := ((Tilt.residual h ht).room hr).1
  unfold Tilt.J at hj
  have hk : T.card + U.card < k := by exact_mod_cast (lt_sub_iff_add_lt.mp (sub_pos.mp hj))
  have hn : 0 < n := by
    have := h.1.low
    have hh : (50:ℝ) ≤ b := by exact_mod_cast h.1.size
    exact_mod_cast (lt_of_lt_of_le (mul_pos (by linarith) h.1.pos) this)
  rw [mul_assoc] at hs ht
  rw [left,card_compl,Fintype.card_fin,card_union_of_disjoint ha.2.2.2.2,covered ha.1,covered ha.2.2.1]
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [show n - (T.card*b + U.card*(b+1)) = Tilt.remnant n b U.card - T.card*b by
        unfold Tilt.remnant; omega,
      Nat.cast_sub (by unfold Tilt.remnant; omega),Nat.cast_mul]
    rfl
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  rfl


theorem contribution (Y : Finset (Label n b)) (h : Tilt.narrow n b k)
    (hm : 20*m*(b+1) ≤ n) (ha : Tilt.allowed m T U) {r : ℝ}
    (hc : control Y (left T U) (k-U.card-T.card) r) :
    (((fibre Y).filter (admits (left T U) b (k-U.card-T.card))).card:ℝ) ≤
      ((fibre Y).card * exp r * n) * Tilt.fixed k m U T := by
  obtain ⟨hx,hj,hX,hJ⟩ := sizes h hm ha
  have hn : (left T U).card ≤ n := by simpa using card_le_univ (left T U)
  rw [Tilt.fixed,ite_eq_left ha,Tilt.termWeight,← hX,← hJ,mul_assoc]
  refine (union Y _ _).trans (hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (tilted _ (le_trans (by decide : 2 ≤ 50) h.1.size) hj hx _).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (exp_pos _).le)

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m k : ℕ}

def tally {I : Type} (S : Finset I) (p : I → Prop) : ℝ := (S.filter p).card

theorem tally_le {I : Type} (S : Finset I) {p q : I → Prop} (h : ∀ i ∈ S, p i → q i) :
    tally S p ≤ tally S q :=
  Nat.cast_le.mpr (card_le_card fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1,h i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩)

theorem unions {I J : Type} (S : Finset I) (A : Finset J) (p : J → I → Prop)
    (w : J → ℝ) (h : ∀ j ∈ A, tally S (p j) ≤ w j) :
    tally S (fun i => ∃ j ∈ A, p j i) ≤ ∑ j ∈ A, w j := by
  let f (j : J) := S.filter (p j)
  have hc : (A.biUnion f).card ≤ ∑ j ∈ A, (f j).card := card_biUnion_le
  unfold tally at *
  refine le_trans ?_ (sum_le_sum h)
  rw [← Nat.cast_sum,Nat.cast_le]
  refine le_trans (card_le_card ?_) hc
  intro i hi
  have hx : i ∈ S ∧ ∃ j ∈ A, p j i :=
    (@Finset.mem_filter I (fun i => ∃ j ∈ A, p j i)
      (fun i => Classical.propDecidable _) S i).mp hi
  obtain ⟨hs,j,hj,hp⟩ := hx
  exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hs,hp⟩⟩

def feasible (b m k : ℕ) (G : Graph n) :=
  ∃ T ∈ (seen G b).powerset, ∃ U ∈ (seen G (b+1)).powerset,
    Tilt.allowed m T U ∧ admits (left T U) b (k-U.card-T.card) G

def regular (b m k : ℕ) (r : ℝ) (G : Graph n) :=
  ∀ T ∈ (seen G b).powerset, ∀ U ∈ (seen G (b+1)).powerset,
    Tilt.allowed m T U → control (seen G b) (left T U) (k-U.card-T.card) r

theorem double {I J L : Type} (S : Finset I) (A : Finset J) (B : Finset L)
    (p : I → Prop) (q : J → L → I → Prop) (w : J → L → ℝ) (c : ℝ)
    (h : ∀ i ∈ S, p i → ∃ j ∈ A, ∃ l ∈ B, q j l i)
    (h' : ∀ j ∈ A, ∀ l ∈ B, tally S (q j l) ≤ c * w j l) :
    tally S p ≤ c * ∑ j ∈ A, ∑ l ∈ B, w j l := by
  let a j i := ∃ l ∈ B, q j l i
  rw [mul_sum]
  refine le_trans (tally_le S h) (unions S _ a _ ?_)
  intro j hj
  rw [mul_sum]
  exact unions S B (q j) _ (h' j hj)

theorem first (h : Tilt.narrow n b k) (hm : 20*m*(b+1) ≤ n) {r : ℝ} {G : Graph n}
    (hc : regular b m k r G) :
    (((fibre (seen G b)).filter (feasible b m k)).card:ℝ) ≤
      ((fibre (seen G b)).card * exp r * n) * exp (Tilt.mixed b m k G) := by
  let S := fibre (seen G b)
  let p (T : Finset (Label n b)) (U : Finset (Label n (b+1))) (H : Graph n) :=
    Tilt.allowed m T U ∧ admits (left T U) b (k-U.card-T.card) H
  have hz : 0 < partition (Tilt.mix b k m G) (seen G b) :=
    (Tilt.mix_pack G).positive _
  rw [Tilt.mixed,totalLog,value,exp_log hz,as_sum]
  refine double S (seen G b).powerset (seen G (b+1)).powerset (feasible b m k)
    p (fun T U => Tilt.fixed k m U T) _ ?_ ?_
  · intro H hs hf
    have hh := (mem_filter.mp hs).2
    unfold feasible at hf
    rw [hh,larger (le_trans (by decide : 2 ≤ 50) h.1.size) hh (Nat.le_succ b)] at hf
    exact hf
  intro T ht U hu
  by_cases ha : Tilt.allowed m T U
  · refine le_trans (tally_le S (q := admits (left T U) b (k-U.card-T.card))
      (fun _ _ hp => hp.2)) (contribution _ h hm ha (hc T ht U hu ha))
  simp [tally,p,ha,Tilt.fixed]

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ}

theorem marginal (p : Graph n → Prop) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ G, p G → (((fibre (seen G b)).filter p).card:ℝ) ≤ (fibre (seen G b)).card * w) :
    ((univ.filter p).card:ℝ) ≤ Fintype.card (Graph n) * w := by
  let f (G : Graph n) := seen G b
  let a (G : Graph n) : ℝ := if p G then 1 else 0
  have ha (S : Finset (Graph n)) : (∑ G ∈ S, a G) = ((S.filter p).card:ℝ) := by
    unfold a
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [← ha,← card_univ,← nsmul_eq_mul,← sum_const,
    ← sum_fiberwise_of_maps_to (t := univ) (g := f) (fun _ _ => mem_univ _),
    ← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _) (fun _ => w)]
  apply sum_le_sum
  intro Y _
  rw [ha,sum_const,nsmul_eq_mul]
  change (((fibre Y).filter p).card:ℝ) ≤ (fibre Y).card * w
  by_cases hh : ((fibre Y).filter p).Nonempty
  · obtain ⟨G,hG⟩ := hh
    rw [← (mem_filter.mp (mem_filter.mp hG).1).2]
    exact h G (mem_filter.mp hG).2
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,Nat.cast_zero]
  positivity

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ}

def bad (b m : ℕ) (k : Graph n → ℕ) (r t : ℝ) (G : Graph n) :=
  Tilt.narrow n b (k G) ∧ regular b m (k G) r G ∧
  Tilt.mixed b m (k G) G ≤ -t ∧ feasible b m (k G) G

theorem adaptive {k : Graph n → ℕ} (hm : 20*m*(b+1) ≤ n)
    (hk : ∀ G H, seen G b = seen H b → k G = k H) (r t : ℝ) :
    ((univ.filter (bad b m k r t)).card:ℝ) ≤
      Fintype.card (Graph n) * (n * exp (r-t)) := by
  apply marginal (b := b) _ (by positivity)
  intro G hG
  have he : (fibre (seen G b)).filter (bad b m k r t) ⊆
      (fibre (seen G b)).filter (feasible b m (k G)) := by
    intro H hH
    obtain ⟨hs,_,_,_,hf⟩ := mem_filter.mp hH
    rw [hk H G (mem_filter.mp hs).2] at hf
    exact mem_filter.mpr ⟨hs,hf⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card he))
    ((first hG.1 hm hG.2.1).trans ?_)
  rw [sub_eq_add_neg,exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hG.2.2.1) (by positivity)) ?_
  exact le_of_eq (by ring)

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ}

theorem root_eq (hb : 2 ≤ b) {G H : Graph n} (he : seen G b = seen H b) :
    Root.root b m G = Root.root b m H := by
  have hx (K : ℝ) : Tilt.mixed b m K G = Tilt.mixed b m K H := by
    unfold Tilt.mixed totalLog value
    rw [as_sum,as_sum,he]
    simp only [Tilt.mix,larger hb he (Nat.le_succ b)]
  unfold Root.root
  simp only [hx]

def lower (b m : ℕ) (t : ℝ) (G : Graph n) := ⌊Root.root b m G - t⌋₊

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ} {t K : ℝ} {G : Graph n}
theorem safe (hn : 0 < n) (hb : 50 ≤ b)
    (ht : 0 ≤ t) (h : 4*(t+1)*(b:ℝ)^2 ≤ n) (hg : Root.valid b m G)
    (hk : |K - Root.root b m G| ≤ t+1) : Tilt.narrow n b K := by
  have hb' : (50:ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := hg.1
  unfold Root.low Root.atGap at hl
  unfold Root.high Root.atGap at hu
  rw [div_le_iff₀ (by linarith)] at hl
  rw [le_div_iff₀ (by linarith)] at hu
  obtain ⟨ha,hc⟩ := abs_le.mp hk
  have he : 4*(t+1)*(b:ℝ)*b ≤ n := by linarith
  have hf : 4*(t+1)*(b:ℝ) ≤ Root.root b m G := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < b by positivity)
    linarith [(Root.fits_Icc hn hb hg.1).1.pos]
  have hi : (n:ℝ) ≤ (b-2:ℝ)*K := by
    linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (b-2:ℝ) by linarith)]
  have hj : (b-4:ℝ)*K ≤ n := by
    linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ (b-4:ℝ) by linarith)]
  have hp : 0 < K := pos_of_mul_pos_right (hn'.trans_le hi) (by linarith)
  exact ⟨⟨hb,hp,by linarith,hi⟩,hj⟩


theorem left_of_root (hn : 0 < n) (hb : 50 ≤ b)
    (ht : 0 ≤ t) (h : 4*(t+1)*(b:ℝ)^2 ≤ n) (hg : Root.valid b m G)
    (hm : 20*m*(b+1) ≤ n) (hs : Mixed.steep n b) :
    Tilt.narrow n b (lower b m t G) ∧ Tilt.mixed b m (lower b m t G) G ≤ -t := by
  have hp := (safe hn hb ht h hg
    (K := Root.root b m G - t) (by rw [show Root.root b m G - t - Root.root b m G = -t by ring, abs_neg,abs_of_nonneg ht]; linarith)).1.pos
  have hl : (lower b m t G:ℝ) ≤ Root.root b m G - t := Nat.floor_le hp.le
  have hu : Root.root b m G - t < (lower b m t G:ℝ) + 1 := Nat.lt_floor_add_one _
  have hk := safe hn hb ht h hg (K := lower b m t G)
    (abs_le.mpr ⟨by linarith,by linarith⟩)
  have he := Root.mixed_rise hk (Root.fits_Icc hn hb hg.1) hs hm (by linarith) G
  exact ⟨hk,by linarith [hg.2.1]⟩

end Residue

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Residue
variable {n b m : ℕ} {t : ℝ}

def under (b m : ℕ) (r t : ℝ) (G : Graph n) :=
  Root.valid b m G ∧ regular b m (lower b m t G) r G ∧ feasible b m (lower b m t G) G

theorem at_lower (hn : 0 < n) (hb : 50 ≤ b)
    (ht : 0 ≤ t) (h : 4*(t+1)*(b:ℝ)^2 ≤ n)
    (hm : 20*m*(b+1) ≤ n) (hs : Mixed.steep n b) (r : ℝ) :
    ((univ.filter (under (n := n) b m r t)).card:ℝ) ≤
      Fintype.card (Graph n) * (n * exp (r-t)) := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (adaptive (k := lower b m t) hm (fun G H he => by
      unfold lower
      rw [root_eq (le_trans (by decide : 2 ≤ 50) hb) he]) r t)
  intro G hG
  obtain ⟨hu,hg,hc,hf⟩ := mem_filter.mp hG
  obtain ⟨hk,he⟩ := left_of_root hn hb ht h hg hm hs
  exact mem_filter.mpr ⟨hu,hk,hc,he,hf⟩

end Residue
#print axioms Residue.first
#print axioms Residue.at_lower

end Response.Zigzag.Replica
end
