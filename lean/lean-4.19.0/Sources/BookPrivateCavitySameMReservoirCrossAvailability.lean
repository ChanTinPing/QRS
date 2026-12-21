module

public import BookPrivateCavitySameMReservoirGraphParity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def fullNeighbors (A : V→V→Bool) (x : V) : Finset V :=
  Finset.univ.filter (fun y => A x y=true)

def blockedExposedCut (A : V→V→Bool) (S : Finset V) : Finset (V×V) :=
  (S ×ˢ Sᶜ).filter (fun xy => ∃ w, A xy.1 w=true ∧ A xy.2 w=true)

def availableExposedCut (A : V→V→Bool) (S : Finset V) : Finset (V×V) :=
  (S ×ˢ Sᶜ).filter (fun xy => ¬∃ w, A xy.1 w=true ∧ A xy.2 w=true)

noncomputable def degreeReal (A : V→V→Bool) (x : V) : ℝ := ((fullNeighbors A x).card:ℝ)

noncomputable def cutWedgeMass (A : V→V→Bool) (S : Finset V) : ℝ :=
  ∑ x∈S,∑ y∈Sᶜ,∑ w, edgeWeight A x w*edgeWeight A y w

omit [DecidableEq V] in
theorem degreeReal_sum (A : V→V→Bool) (x : V) :
    degreeReal A x=∑ y,edgeWeight A x y := by
  unfold degreeReal fullNeighbors edgeWeight
  rw [Finset.card_filter,Nat.cast_sum]
  exact Finset.sum_congr rfl fun y _ => by cases h : A x y <;> simp [h]

theorem blockedExposedCut_le_wedges (A : V→V→Bool) (S : Finset V) :
    ((blockedExposedCut A S).card:ℝ)≤cutWedgeMass A S := by
  unfold blockedExposedCut cutWedgeMass
  rw [Finset.card_filter,Nat.cast_sum]
  rw [← Finset.sum_product S Sᶜ (fun xy : V×V => ∑ w, edgeWeight A xy.1 w * edgeWeight A xy.2 w)]
  refine Finset.sum_le_sum fun xy _ => ?_
  by_cases h : ∃ w,A xy.1 w=true ∧ A xy.2 w=true
  · rw [if_pos h, Nat.cast_one]
    obtain ⟨w,hx,hy⟩ := h
    have he := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun w => edgeWeight A xy.1 w*edgeWeight A xy.2 w)
      (fun w _ => mul_nonneg (by unfold edgeWeight; split <;> norm_num) (by unfold edgeWeight; split <;> norm_num)) (Finset.mem_univ w)
    have ee : edgeWeight A xy.1 w * edgeWeight A xy.2 w = 1 := by simp [edgeWeight,hx,hy]
    simpa only [ee] using he
  · simp only [if_neg h,Nat.cast_zero]
    refine Finset.sum_nonneg fun w _ => ?_
    exact mul_nonneg (by unfold edgeWeight; split <;> norm_num) (by unfold edgeWeight; split <;> norm_num)

theorem cutWedgeMass_max_degree (A : V→V→Bool) (S : Finset V) (d : ℝ) (hd : 0≤d)
    (hSym : ∀ x y,A x y=A y x) (hD : ∀ x,degreeReal A x≤d) :
    cutWedgeMass A S≤(S.card:ℝ)*d^2 := by
  unfold cutWedgeMass
  calc
    _ = ∑ x∈S,∑ w,edgeWeight A x w*(∑ y∈Sᶜ,edgeWeight A y w) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      simp_rw [←Finset.mul_sum]
    _ ≤ ∑ x∈S,d^2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hy (w : V) : (∑ y∈Sᶜ,edgeWeight A y w)≤d := by
        have he : (∑ y∈Sᶜ,edgeWeight A y w) = ∑ y∈Sᶜ,edgeWeight A w y := by
          exact Finset.sum_congr rfl (fun y _ => by simp [edgeWeight,hSym y w])
        rw [he]
        apply le_trans _ (hD w)
        rw [degreeReal_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by unfold edgeWeight; split <;> norm_num)
      calc
        _ ≤ ∑ w,edgeWeight A x w*d :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hy w) (by unfold edgeWeight; split <;> norm_num)
        _ = degreeReal A x*d := by rw [←Finset.sum_mul,degreeReal_sum]
        _ ≤ d^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right (hD x) hd
    _ = _ := by simp [nsmul_eq_mul]

theorem cutWedgeMass_degree_square (A : V→V→Bool) (S : Finset V)
    (hSym : ∀ x y,A x y=A y x) :
    cutWedgeMass A S≤(∑ w,(degreeReal A w)^2)/4 := by
  unfold cutWedgeMass
  have hReindex :
      (∑ x∈S,∑ y∈Sᶜ,∑ w,edgeWeight A x w*edgeWeight A y w) =
        ∑ w,(∑ x∈S,edgeWeight A w x)*(∑ y∈Sᶜ,edgeWeight A w y) := by
    have h1 (x : V) : (∑ y∈Sᶜ,∑ w,edgeWeight A x w*edgeWeight A y w) =
        ∑ w,∑ y∈Sᶜ,edgeWeight A x w*edgeWeight A y w := Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hS (x : V) : edgeWeight A x w=edgeWeight A w x := by simp [edgeWeight,hSym x w]
    simp_rw [hS,←Finset.mul_sum,←Finset.sum_mul]
  rw [hReindex,Finset.sum_div]
  apply Finset.sum_le_sum
  intro w _
  have he : (∑ x∈S,edgeWeight A w x)+(∑ y∈Sᶜ,edgeWeight A w y)=degreeReal A w := by
    rw [degreeReal_sum]
    exact Finset.sum_add_sum_compl _ _
  rw [←he]
  nlinarith [sq_nonneg ((∑ x∈S,edgeWeight A w x)-(∑ y∈Sᶜ,edgeWeight A w y))]

theorem availableExposedCut_card (A : V→V→Bool) (S : Finset V) :
    (availableExposedCut A S).card+(blockedExposedCut A S).card =
      S.card*(Fintype.card V-S.card) := by
  unfold availableExposedCut blockedExposedCut
  rw [add_comm,Finset.filter_card_add_filter_neg_card_eq_card,Finset.card_product,Finset.card_compl]

theorem availableExposedCut_fraction (A : V→V→Bool) (S : Finset V) (d : ℝ)
    (hd : 0≤d) (hSym : ∀ x y,A x y=A y x) (hD : ∀ x,degreeReal A x≤d)
    (hscale : d^2≤(3/5:ℝ)*Fintype.card V) (hS : (S.card:ℝ)≤Fintype.card V/2) :
    (S.card:ℝ)*(Fintype.card V-S.card)/5≤(availableExposedCut A S).card := by
  have hcard := availableExposedCut_card A S
  have hsN : S.card ≤ Fintype.card V := Finset.card_le_univ _
  have he := congrArg (fun x:ℕ => (x:ℝ)) hcard
  push_cast [Nat.cast_sub hsN] at he
  have hw := blockedExposedCut_le_wedges A S
  have hb : ((blockedExposedCut A S).card:ℝ) ≤
      (4/5:ℝ)*(S.card:ℝ)*(Fintype.card V-S.card) := by
    by_cases hs : (S.card:ℝ)≤Fintype.card V/4
    · have h₁ := hw.trans (cutWedgeMass_max_degree A S d hd hSym hD)
      have h₂ := mul_le_mul_of_nonneg_left hscale (show (0:ℝ)≤S.card by positivity)
      have h₃ := mul_nonneg (show (0:ℝ)≤S.card by positivity)
        (show (0:ℝ)≤(Fintype.card V:ℝ)/4-S.card by linarith)
      nlinarith
    · have h₁ := hw.trans (cutWedgeMass_degree_square A S hSym)
      have h₂ : (∑ w,(degreeReal A w)^2) ≤ (Fintype.card V:ℝ)*((3/5:ℝ)*Fintype.card V) := by
        calc
          _ ≤ ∑ _ : V, (3/5:ℝ)*Fintype.card V := by
            refine Finset.sum_le_sum fun w _ => (pow_le_pow_left₀ (by unfold degreeReal; positivity) (hD w) 2).trans hscale
          _ = _ := by simp [nsmul_eq_mul]
      have h₃ := mul_nonneg
        (show (0:ℝ)≤(S.card:ℝ)-(Fintype.card V:ℝ)/4 by linarith)
        (show (0:ℝ)≤3*(Fintype.card V:ℝ)/4-S.card by linarith [show (0:ℝ)≤Fintype.card V by positivity])
      nlinarith
  nlinarith

end JSP960.BookPrivateCavity.SameM.Reservoir
