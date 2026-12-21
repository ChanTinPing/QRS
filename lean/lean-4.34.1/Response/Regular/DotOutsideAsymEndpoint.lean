module

public import Response.Regular.DotOutsideLiteral
public import Response.Regular.DotOutsideDecay
@[expose] public section

/-! The actual regular-colouring negative sign, isolated from its already
proved ordinary simplicity limit. -/

open Filter Equiv Finset Real Response.ER
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

def regularPairingPay {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (a : UnitInterval)
    (m n : ℕ) : ℝ :=
  probabilityPay hk a
    (liftEnsemble (vertexOf (n:=n) (d:=d)) (vertexOf_surj hd) (initial univ))
    m (n*d/2) 0

def explicitPairing (d n : ℕ) : socket n d → socket n d :=
  if h : Even (n*d) then chosenAdjacent h else id

theorem explicitPairing_good (d : ℕ) :
    ∀ᶠ n in admissible d, Function.Involutive (explicitPairing d n) ∧
      ∀ s, explicitPairing d n s ≠ s := by
  have HE : ∀ᶠ n in admissible d, Even (n*d) := by
    apply Eventually.filter_mono (show admissible d ≤ 𝓟 {n | Even (d*n)} from inf_le_right)
    apply eventually_principal.mpr
    intro n h
    simpa [mul_comm] using h
  filter_upwards [HE] with n hn
  simp only [explicitPairing,dite_eq_left hn]
  exact ⟨chosenAdjacent_involutive hn,chosenAdjacent_free hn⟩

theorem regularPairingPay_tendsto_zero {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (a : UnitInterval) (ha : 0 < a.val)
    (stop : log (Response.Regular.Z ((1-a.val)/k) k d) -
      (d:ℝ)/2 * log (Response.ER.q k a.val a.val) < 0) :
    ∃ m, Tendsto (regularPairingPay hk hd a m) atTop (𝓝 0) := by
  let q := Response.ER.q k a.val a.val
  let z := Response.Regular.Z ((1-a.val)/k) k d
  have qpos : 0 < q := q_pos hk a a
  have q1 : q ≤ 1 := by
    unfold q Response.ER.q
    exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr a.property.2) (sub_nonneg.mpr a.property.2)) (Nat.cast_nonneg _))
  have zpos : 0 < z := by
    unfold z
    rw [← regular_vertex_identity hk]
    have kr : (2:ℝ) ≤ k := by exact_mod_cast hk
    have pos : 0 < 1-1/(k:ℝ) := sub_pos.mpr ((div_lt_iff₀ (by linarith : 0<(k:ℝ))).mpr (by linarith))
    exact (pow_pos pos d).trans_le (by
      simpa using Response.ER.lower hk (List.replicate d a.val) (fun u hu => by
        have eq : u=a.val := List.eq_of_mem_replicate hu
        rw [eq]
        exact a.property))
  obtain ⟨δ,hδ,_,m,C,c₁,c₂,HC,H₁,H₂,H⟩ :=
    effective_decay zpos ha a.property.2 qpos q1 hd stop
  refine ⟨m,?_⟩
  have nT : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have E₁ : Tendsto (fun n : ℕ => exp (-c₁*n)) atTop (𝓝 0) := by
    have L := tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos (-c₁)).le
      (exp_lt_one_iff.mpr (neg_neg_of_pos H₁))
    simpa only [← exp_natCast_mul,mul_comm] using L
  have E₂ : Tendsto (fun n : ℕ => (n:ℝ)*(d:ℝ)*exp (-c₂*n)) atTop (𝓝 0) := by
    have cT : Tendsto (fun n : ℕ => c₂*(n:ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos H₂).mpr nT
    have L := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp cT).const_mul ((d:ℝ)/c₂)
    have HR : (fun n : ℕ => ((d:ℝ)/c₂) * ((c₂*(n:ℝ))^1 * exp (-(c₂*(n:ℝ))))) =
        fun n : ℕ => (n:ℝ)*(d:ℝ)*exp (-c₂*n) := by
      funext n
      rw [pow_one,← neg_mul]
      field_simp [H₂.ne']
    have L' : Tendsto (fun n : ℕ => ((d:ℝ)/c₂)*((c₂*(n:ℝ))^1*exp (-(c₂*(n:ℝ)))))
        atTop (𝓝 0) := by simpa only [Function.comp_def,mul_zero] using L
    rwa [HR] at L'
  have right : Tendsto (fun n : ℕ => C*(exp (-c₁*n)+(n:ℝ)*(d:ℝ)*exp (-c₂*n))) atTop (𝓝 0) := by
    simpa using (E₁.add E₂).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds right
  · exact Eventually.of_forall fun n =>
      (probabilityPay_unit hk a (liftEnsemble vertexOf (vertexOf_surj hd) (initial univ)) m (n*d/2) 0).1
  · filter_upwards [H] with n hn
    let N := n*d
    let T := ⌊(1-δ)*(N:ℝ)⌋₊
    let r := ⌊δ*(N:ℝ)/2⌋₊
    have hT : T ≤ N := hn.1
    have hR : 2 ≤ r := hn.2.1
    have f := finite_full_pair_colour_bound hk a ha (vertexOf (n:=n) (d:=d)) (vertexOf_surj hd)
      d m T r hT hR (regular_fibre_counts (socketCoordinates n d)) (show 0 ≤ δ/2 by positivity)
    exact f.trans (by
      simpa [z,q,N,T,r,upperNumerator,Nat.cast_mul,Fintype.card_fin] using hn.2.2)

theorem regular_negative_from_simplicity {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    (a : UnitInterval) (ha : 0 < a.val)
    (stop : log (Response.Regular.Z ((1-a.val)/k) k d) -
      (d:ℝ)/2 * log (Response.ER.q k a.val a.val) < 0)
    {s : ℝ} (hs : 0 < s)
    (simple : Tendsto (fun n => pairingSimpleMass (explicitPairing d n)) (admissible d) (𝓝 s)) :
    Tendsto (cdf d k) (admissible d) (𝓝 0) := by
  obtain ⟨m,h⟩ := regularPairingPay_tendsto_zero hk hd a ha stop
  have right : Tendsto (fun n => regularPairingPay hk hd a m n / pairingSimpleMass (explicitPairing d n))
      (admissible d) (𝓝 0) := by
    have Q := (h.mono_left (show admissible d ≤ atTop from inf_le_left)).div simple hs.ne'
    change Tendsto (fun n => regularPairingPay hk hd a m n / pairingSimpleMass (explicitPairing d n))
      (admissible d) (𝓝 ((0:ℝ)/s)) at Q
    simpa only [zero_div] using Q
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds right
    (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
  have HE : ∀ᶠ n in admissible d, Even (n*d) := by
    apply Eventually.filter_mono (show admissible d ≤ 𝓟 {n | Even (d*n)} from inf_le_right)
    apply eventually_principal.mpr
    intro n h
    simpa [mul_comm] using h
  filter_upwards [HE] with n hn
  simpa [regularPairingPay,explicitPairing,hn] using cdf_le_literal_probability hk hd a m hn

#print axioms regularPairingPay_tendsto_zero
#print axioms regular_negative_from_simplicity
end Response.Regular.DotOuter

