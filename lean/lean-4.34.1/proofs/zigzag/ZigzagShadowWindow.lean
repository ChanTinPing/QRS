module

public import ZigzagShadowCount
@[expose] public section

/-! On the high side, all smaller classes created by conditional repair
are negligible even on the scale of the smaller-layer fluctuations. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Shadow
open Residue
variable {n b : ℕ} {L ε C D : ℝ}

def excess (b : ℕ) (L : ℝ) (G : Graph n) :=
  L < ((affected (seen G (b+1)) G).card:ℝ)

def bad (b : ℕ) (L C D : ℝ) (G : Graph n) :=
  (count (b+1) G:ℝ) ≤ C ∧ Hazard.dirt (seen G (b+1)) ≤ D ∧ excess b L G

theorem whole (hn : 0 < n) (hL : 0 < L) (he : 0 ≤ ε)
    (hs : (b:ℝ)+C ≤ n/2) (hd : (b+1:ℝ)*2^b*D ≤ (n:ℝ)/2*(L*ε)) :
    fraction (univ.filter (bad (n:=n) b L C D)) ≤ ε := by
  rw [fraction,div_le_iff₀ (by positivity),mul_comm]
  refine Residue.marginal (b:=b+1) (bad b L C D) he ?_
  intro G hg
  have hh : ((seen G (b+1)).card:ℝ) ≤ C := hg.1
  have hn' : (0:ℝ) < n := by positivity
  have hx : (n:ℝ)/2 ≤ ((n-b-(seen G (b+1)).card:ℕ):ℝ) := by
    have h' : b+(seen G (b+1)).card ≤ n := by
      exact_mod_cast (show (b:ℝ)+(seen G (b+1)).card ≤ n by linarith)
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    linarith
  have hc := conditional_tail (seen G (b+1)) hL (lt_of_lt_of_le (by positivity) hx)
    ((mul_le_mul_of_nonneg_left hg.2.1 (by positivity : 0 ≤ (b+1:ℝ)*2^b)).trans
      (hd.trans (mul_le_mul_of_nonneg_right hx (by positivity))))
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hc
  intro H hH
  obtain ⟨hf,hg'⟩ := mem_filter.mp hH
  have hv := hg'.2.2
  unfold excess at hv
  rw [(mem_filter.mp hf).2] at hv
  exact mem_filter.mpr ⟨hf,hv⟩

variable {u A B : ℕ → ℕ} {δ v : ℝ}

theorem negligible (h : Peak u A δ) (hb : Peak u B (1+δ))
    (hab : ∀ᶠ i in atTop, A i = B i+1) (h0 : 0 ≤ δ) (h1 : δ < 1) (hv : δ < v) :
    rare (u:=u) fun i => univ.filter (excess (B i) ((u i:ℝ)^v)) := by
  let s := (v-δ)/3
  let c := (1+δ)/2
  have hs : 0 < s := by unfold s; linarith
  have hc : δ < c := by unfold c; linarith
  have hc' : c < 1 := by unfold c; linarith
  let L i := (u i:ℝ)^v
  let C i := (u i:ℝ)^c
  let D i := (u i:ℝ)^(δ-1+s)
  let E i := (u i:ℝ)^(-s)
  have hn := OrderAt.base h.large
  have hl := hn.power v
  have hd := hn.power (δ-1+s)
  have he := hn.power (-s)
  have hC := hn.power c
  have half := hn.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  have hu := (hb.small.add hC h.large).smaller half h.large (by
    rw [max_lt_iff];constructor <;> linarith)
  have ht := ((((hb.small.add (OrderAt.fixed h.large zero_lt_one) h.large).mul
    hb.dyadic).mul hd)).smaller (half.mul (hl.mul he)) h.large (by
      rw [max_self]; unfold s; linarith)
  have good : rare (u:=u) (fun i => univ.filter (bad (B i) (L i) (C i) (D i))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he.zero h.large (by linarith))
    · exact Eventually.of_forall fun _ => fraction_nonneg _
    filter_upwards [h.large.eventually (eventually_gt_atTop 0),hl.pos,he.pos,hu,ht]
      with i hi hl' he' hu' ht'
    exact whole hi hl' he'.le hu'.le ht'.le
  refine rare.sub ((count_tail h hC (by linarith)).add
    ((Hazard.sparse_dirt_rare h h0 h1 (show δ-1 < δ-1+s by linarith)).add good)) ?_
  filter_upwards [hab] with i hi G hg
  by_contra hn'
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hn'
  rw [hi] at hn'
  exact hn'.2.2 ⟨hn'.1,hn'.2.1,(mem_filter.mp hg).2⟩

#print axioms negligible
end Response.Zigzag.Replica.Shadow
