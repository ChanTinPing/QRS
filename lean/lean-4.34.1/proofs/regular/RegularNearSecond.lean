module

public import RegularNear
public import Response.Regular.TwinKeep
@[expose] public section

open Finset Real Filter Topology Equiv Response.ER Response.ER.Profile Response.ER.Warning
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n j : ℕ} {η δ ρ p : ℝ}

omit [DecidableEq V] [Fintype E] in
theorem satisfies_frequencies (hk : 0 < k) (φ : E × Bool ≃ V × Fin (n+1))
    {r b L : ℕ} {s t : ℝ} (σ : Perm (E × Bool))
    (hl : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (cost : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ))
    (bit : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) ≤ ρ*Fintype.card V)
    (rad : ((2*r:ℕ):ℝ) ≤ ρ*Fintype.card V)
    (u : Finset (Msg V k n))
    (ha : ∀ m ∈ u, let G := groupedNet φ σ
      G.Valid m (hard G m) ∧ keep G δ r b L s t m (hard G m) ∧ FrequencyBounds G j δ t m) :
    MixedCut (groupedNet φ σ) u j δ ρ := by
  rcases u.eq_empty_or_nonempty with z|⟨m,hm⟩
  · exact Or.inl z
  obtain ⟨bad,hs,z⟩ := (ha m hm).2.1.2.2.2.1
  let : Nonempty (V → V) := ⟨id⟩
  choose! B f using fun y (hy : y ∈ u) => eligible hk (ha _ hy).1 (ha _ hy).2.1
  refine Or.inr ⟨bad,L,b,r,t,B,hl,hb,ht,hs,?_,?_,rad,f,
    fun _ v => (ha _ v).2.2,fun _ v => (ha _ v).2.1.2.2.2.2⟩
  · rw [Nat.cast_add]; exact (add_le_add (add_le_add z le_rfl) le_rfl).trans cost
  · rw [Nat.cast_add]; exact (add_le_add z le_rfl).trans bit

theorem satisfies_mixed (g : FixedInput (Fin k) n p)
    (N : 0 < Fintype.card V) (win : Limits k n p δ) (hd : δ ≤ 0.001)
    (small : exp η-1 ≤ δ/2) (φ : E × Bool ≃ V × Fin (n+1))
    {r b L : ℕ} {s t : ℝ} (σ : Perm (E × Bool))
    (hl : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (cost : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ))
    (bit : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) ≤ ρ*Fintype.card V)
    (rad : ((2*r:ℕ):ℝ) ≤ ρ*Fintype.card V)
    (sm : exp η-1 + ((k:ℝ)/Fintype.card V)*(2*t) ≤ min δ (1/((j:ℝ)+1)))
    (u : Finset (Msg V k n))
    (hm : ∀ m ∈ u, ∃ P : StarProfile V E g η, m ∈ restricted P φ δ r b L s t σ) :
    MixedCut (groupedNet φ σ) u j δ ρ := by
  have kk := g.many
  rw [Fintype.card_fin] at kk
  apply satisfies_frequencies (by omega) φ σ hl hb ht cost bit rad
  intro m h
  obtain ⟨P,hP⟩ := hm m h
  obtain ⟨v,e⟩ := mem_filter.mp hP
  obtain ⟨typ,x,val⟩ := (mem_filter.mp v).2
  obtain ⟨lo,hi,_⟩ := centre_bounds P typ N win hd small
  exact ⟨by rw [hard,← ((valid_tape _ rfl m x).mp val).2.2]; exact val,
    e,hi,lo,fun _ hf => frequency P rfl typ N sm hf⟩

set_option maxHeartbeats 600000 in
omit [DecidableEq V] in
theorem cover_mixed (hk : 0 < k) (hd : 0 < δ)
    (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (u : Finset (Msg V k n))
    (h : MixedCut (groupedNet φ σ) u j δ ρ) :
    ((middle (groupedNet φ σ) u δ).card:ℝ) ≤
      exp (-(Fintype.card V*(0.64/k))) *
      ∑ a ∈ middleFamily V k j δ, budget clash 0 (a ∘ (sites φ ∘ σ)) := by
  let G := groupedNet φ σ
  let w := middleFamily V k j δ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (proper_pair_bound (sites φ ∘ σ) w)
    (exp_pos _).le)
  rcases h with z|⟨bad,l,b,r,t,B,hl,hb,ht,sparse,gap,_,_,ok,typ,_⟩
  · rw [z,show middle (groupedNet φ σ) ∅ δ = (∅ : Finset (Msg V k n × Msg V k n)) by
      simp [middle],card_empty,Nat.cast_zero]; positivity
  have su (a) (ha : a ∈ middle G u δ) := mem_product.mp (mem_filter.mp ha).1
  refine bit_saving (Nat.cast_nonneg _) hk ?_ gap
  refine pairs G colourTest t hl hb sparse (turns φ σ) u _ _ B ok su ?_ ?_ ht
  · intro a ha f hf d hy
    have lift {m : Msg V k n} (hm : m ∈ u) {c : V → Fin k}
        (hc : c ∈ colours G colourTest (2*t) m) : liftsHard (hard G m) c := by
      intro v i hi
      exact (((valid rfl (ok _ hm)).centre v i).mp hi _).mp ((admissible hc).1 v)
    obtain ⟨x,y⟩ := su a ha
    refine proper_pair_mem (sites φ ∘ σ) w f d ?_
      (transfers φ σ (proper G _ _ (ok _ x) hf)) (transfers φ σ (proper G _ _ (ok _ y) hy))
    exact lifted_middle hd (lift x hf) (lift y hy)
      (typ _ x).2.1 (typ _ y).2.1
      ((typ _ x).2.2 _ hf) ((typ _ y).2.2 _ hy)
      (mem_filter.mp ha).2
  · intro i v c
    unfold colourTest
    split <;> norm_num

set_option maxHeartbeats 600000 in
theorem second_mixed {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 0.001)
    (ht : 100*exp 2*δ ≤ 0.05) :
    ∀ᶠ k : ℕ in atTop, ∀ n, MiddleBand k (n+1) →
      ∀ ε : ℝ, 0 < ε → ∃ (j : ℕ) (ρ : ℝ), 0 < ρ ∧ ∀ᶠ N : ℕ in atTop,
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
        (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Msg V k n)),
        Fintype.card V = N → (∀ σ, MixedCut (groupedNet φ σ) (u σ) j δ ρ) →
        permAvg (fun σ => ((u σ).card:ℝ)^2) ≤
          permAvg (fun σ => ((low (groupedNet φ σ) (u σ) δ).card:ℝ)) +
          permAvg (fun σ => ((u σ).card:ℝ)) * exp (ε*N) + exp (-(N*(0.02/k))) := by
  filter_upwards [ordinary_middle hd hu ht, eventually_gt_atTop (0:ℕ)] with k result hk
  intro n win ε he
  obtain ⟨j,mid⟩ := result (n+1) win
  obtain ⟨ρ,hp,z⟩ := near_bound_mixed k he hu
  refine ⟨j,ρ,hp,?_⟩
  filter_upwards [mid,z] with N ordinary nb
  intro V E _ _ _ _ φ u card cut
  have w := ordinary (sites φ) (middleFamily V k j δ) card (regular φ)
    (fun _ h => (mem_filter.mp h).2)
  have m : permAvg (fun σ => ((middle (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
      exp (-(N*(0.02/k))) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left w
      (exp_pos (-(N*(0.64/k:ℝ)))).le).trans_eq (by rw [← exp_add]; congr 1; ring))
    unfold permAvg pairCount Profile.shuffled
    rw [← mul_div_assoc,Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
    have h := cover_mixed hk hd φ σ _ (cut σ)
    rw [card] at h
    exact h
  have b (σ) := (split (groupedNet φ σ) (u σ) δ).trans
    (add_le_add (add_le_add le_rfl (nb _ _ j rfl card (cut σ))) le_rfl)
  refine le_trans ?_ (add_le_add le_rfl m)
  have t := Finset.sum_le_sum (s:=univ) (fun σ _ => b σ)
  unfold permAvg
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul] at t
  rw [div_mul_eq_mul_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right t (by positivity)

end Response.Regular.Twin
