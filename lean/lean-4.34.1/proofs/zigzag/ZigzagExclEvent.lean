module

public import ZigzagExclMatching
@[expose] public section

/-! Exclusion at a fixed number of colours under the ordinary graph law. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica.Laplace
open Residue
variable {n a b : ℕ} {Y : Finset (Label n a)} {J : Finset (Label n b)}
  {s t : Label n b} {G : Graph n} {E : ER.Edges n} {r : ℝ}

variable {k : ℕ} {e w d z B u : ℝ}

def excluded (n b k : ℕ) (e w d r z u : ℝ) (G : Graph n) :=
  chi G ≤ k ∧ count (b+1+1) G = 0 ∧ Typical (seen G (b+1)) w d r z ∧
    Menu.score (b+1) b e (center n b e) k G ≤ -u

theorem from_chi (h : Ready n b e w d r z) (hk : k ≤ n)
    (hg : excluded n b k e w d r z u G) :
    ∃ T ⊆ seen G (b+1), apart T ∧ Tilt.fits n (b+1) T.card ∧
      admits (used T)ᶜ (b+1) (k-T.card) G := by
  obtain ⟨P,hP,hk',hc⟩ := exact_size G (by omega : 1 ≤ b+1)
    (by rw [hg.2.1,add_zero];exact hg.1) hk
  have hy : chosen (b+1+1) P = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    have hh := hc t.val (mem_filter.mp ht).2
    rw [(mem_powersetCard.mp t.property).2] at hh
    omega
  obtain ⟨ht,ha⟩ := hP.chosen_ok (b+1)
  refine ⟨_,ht,ha,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (card_le_card ht)).trans hg.2.2.1.size)
      (by positivity : (0:ℝ) ≤ b+1)
    unfold Tilt.fits
    exact_mod_cast (show (20:ℝ)*(chosen (b+1) P).card*(b+1:ℝ) ≤ n by
      linarith [h.sparse,show (0:ℝ) ≤ (chosen (b+1) P).card*(b+1:ℝ) by positivity])
  have hr := hP.rest (b := b+1) (fun D hd => (hc D hd).trans (Nat.le_succ _))
  simpa [hy,left,used,hk'] using hr

def matchingMass (Y : Finset (Label n (b+1))) (k : ℕ) (e : ℝ)
    (T : Finset (Label n (b+1))) :=
  if T ⊆ Y ∧ apart T ∧ Tilt.fits n (b+1) T.card then
    ∑ P ∈ parts (used T)ᶜ (b+1) (k-T.card), partitionSum Y e b P
  else 0

theorem matching_nn (Y : Finset (Label n (b+1))) (k : ℕ) (e : ℝ)
    (T : Finset (Label n (b+1))) :
    0 ≤ matchingMass Y k e T := by
  unfold matchingMass
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity
  exact le_rfl

set_option maxRecDepth 4096 in
theorem fibre_bound (h : Ready n b e w d r z) (hk : k ≤ n)
    (hK : Tilt.Bracket n (b+1) k) (hc : close n b k e w B)
    (hg : excluded n b k e w d r z u G) :
    (((fibre (seen G (b+1))).filter (excluded n b k e w d r z u)).card:ℝ) ≤
      (fibre (seen G (b+1))).card * (n * exp (expense n b e w d + n*z + B - u)) := by
  let Y := seen G (b+1)
  let Q := excluded n b k e w d r z u
  let A := (fibre Y).filter Q
  let L := Tilt.F (b+1) k G + center n b e + u
  let f (H : Graph n) := exp (-e*(count b H:ℝ))
  let p (T : Finset (Label n (b+1))) (H : Graph n) :=
    (T ⊆ Y ∧ apart T ∧ Tilt.fits n (b+1) T.card) ∧ admits (used T)ᶜ (b+1) (k-T.card) H
  have h1 : (A.card:ℝ)*exp L ≤ ∑ H ∈ A, f H := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro H hh
    obtain ⟨hH,hq⟩ := mem_filter.mp hh
    have hs := (mem_filter.mp hH).2
    have hh' : Tilt.F (b+1) k H = Tilt.F (b+1) k G := by
      unfold Tilt.F readout
      rw [hs]
    have hx := hq.2.2.2
    rw [Menu.score,hh'] at hx
    unfold f L
    exact exp_le_exp.mpr (by linarith only [hx])
  have h2 : ∑ H ∈ A, f H ≤ ∑ T : Finset (Label n (b+1)),
      ∑ H ∈ A, if p T H then f H else 0 := by
    rw [sum_comm]
    apply sum_le_sum
    intro H hh
    obtain ⟨hH,hq⟩ := mem_filter.mp hh
    obtain ⟨T,ht,ha,hf,hd⟩ := from_chi h hk hq
    rw [(mem_filter.mp hH).2] at ht
    refine le_trans ?_ (single_le_sum (f := fun T => if p T H then f H else 0)
      (fun _ _ => by unfold f;split <;> positivity) (mem_univ T))
    rw [ite_eq_left (show p T H from ⟨⟨ht,ha,hf⟩,hd⟩)]
  have h3 (T : Finset (Label n (b+1))) :
      (∑ H ∈ A, if p T H then f H else 0) ≤ matchingMass Y k e T := by
    by_cases ht : T ⊆ Y ∧ apart T ∧ Tilt.fits n (b+1) T.card
    · rw [matchingMass,ite_eq_left ht]
      simp only [partitionSum]
      rw [sum_comm]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show A ⊆ fibre Y from filter_subset _ _)
        (fun _ _ _ => sum_nonneg fun _ _ => by split <;> positivity))
      apply sum_le_sum
      intro H _
      by_cases hh : p T H
      · obtain ⟨P,hp,hl⟩ := hh.2
        rw [ite_eq_left hh]
        refine le_trans ?_ (single_le_sum (f := fun U =>
          if Disjoint H.val (internal U) then exp (-e*(count b H:ℝ)) else 0)
          (fun _ _ => by split <;> positivity) hp)
        rw [ite_eq_left hl]
      rw [ite_eq_right hh]
      exact sum_nonneg fun _ _ => by split <;> positivity
    simp [p,matchingMass,ht]
  have h4 (T : Finset (Label n (b+1))) :
      matchingMass Y k e T ≤
        (fibre Y).card * n * exp (expense n b e w d+n*z+B+center n b e) *
          term (Tilt.weight k) Y T := by
    by_cases ht : T ⊆ Y ∧ apart T ∧ Tilt.fits n (b+1) T.card
    · rw [matchingMass,ite_eq_left ht,term,ite_eq_left ht.1]
      exact per_matching h hg.2.2.1 hK hk hc ht.1 ht.2.1 ht.2.2
    rw [matchingMass,ite_eq_right ht]
    apply mul_nonneg (by positivity)
    unfold term
    split
    · exact Tilt.valid _ _
    exact le_rfl
  have hm := (h1.trans h2).trans (sum_le_sum (s := univ) (fun T _ => (h3 T).trans (h4 T)))
  rw [← mul_sum,← show partition (Tilt.weight k) Y = ∑ T, term (Tilt.weight k) Y T from rfl,← exp_log ((Tilt.pack n (b+1) k).positive Y)] at hm
  change (A.card:ℝ)* exp L ≤ _ * exp (Tilt.F (b+1) k G) at hm
  apply le_of_mul_le_mul_right _ (exp_pos L)
  refine hm.trans_eq ?_
  unfold L
  rw [mul_assoc _ (exp _) (exp _),← exp_add,← mul_assoc, mul_assoc _ (exp _) (exp _),← exp_add]
  unfold Y
  congr 2
  ring
#print axioms fibre_bound

def failures (n b : ℕ) (e w d r z u B : ℝ) (G : Graph n) :=
  ∃ k : ℕ, Tilt.Bracket n (b+1) k ∧ close n b k e w B ∧ excluded n b k e w d r z u G

theorem simultaneous (h : Ready n b e w d r z) (u B : ℝ) :
    ((univ.filter (failures n b e w d r z u B)).card:ℝ) ≤
      Fintype.card (Graph n) * (n^2 * exp (expense n b e w d + n*z + B - u)) := by
  let K := (Icc 1 n).filter fun k : ℕ => Tilt.Bracket n (b+1) k ∧ close n b k e w B
  let W := (n:ℝ) * exp (expense n b e w d + n*z + B - u)
  have hw : 0 ≤ W := by unfold W; positivity
  let q k := excluded n b k e w d r z u
  have hh : ∀ k ∈ K, tally univ (q k) ≤ Fintype.card (Graph n) * W := by
    intro k hk
    obtain ⟨hk',hK,hc⟩ := mem_filter.mp hk
    exact Residue.marginal (b := b+1) _ hw (fun G hG => fibre_bound h (mem_Icc.mp hk').2 hK hc hG)
  refine le_trans (tally_le univ (p := failures n b e w d r z u B)
    (q := fun G => ∃ k ∈ K, q k G) ?_) ?_
  · intro G _ hg
    obtain ⟨k,hK,hc,hg⟩ := hg
    have hk : 0 < k := by exact_mod_cast hK.pos
    have ha : 50 ≤ ((b+1:ℕ):ℝ) := by exact_mod_cast hK.size
    have hk' : k ≤ n := by
      exact_mod_cast (show (k:ℝ) ≤ n by nlinarith [hK.low,hK.pos])
    exact ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hk'⟩,hK,hc⟩,hg⟩
  refine le_trans (unions univ K q _ hh) ?_
  rw [sum_const,nsmul_eq_mul]
  have hl : K.card ≤ n := (card_le_card (filter_subset _ _)).trans (by rw [Nat.card_Icc];omega)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (by positivity)) ?_
  unfold W
  exact le_of_eq (by ring)
#print axioms simultaneous

end Response.Zigzag.Replica.Laplace
end
