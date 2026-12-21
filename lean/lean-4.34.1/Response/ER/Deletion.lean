module

public import Response.ER.Gap
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
variable {V : Type} [Fintype V] (C : Type)

def win (C : Type) (j : ℕ) : Graph V → ℝ := 1 - lost C j

theorem win_low (j : ℕ) : (0 : Graph V → ℝ) ≤ win C j :=
  sub_nonneg.mpr (fun G => (lost_bit C j G).2)
theorem win_high (j : ℕ) : win C j ≤ (1 : Graph V → ℝ) :=
  sub_le_self _ (fun G => (lost_bit C j G).1)

theorem win_order (G : Graph V) {i j : ℕ} (h : i ≤ j) : win C i G ≤ win C j G := by
  have hLost : lost C j G ≤ lost C i G := by
    by_cases hi : ∃ σ : V → Option C, (gone σ).card ≤ i ∧ proper G σ
    · obtain ⟨σ, hc, hσ⟩ := hi
      have hj : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper G τ :=
        ⟨σ, hc.trans h, hσ⟩
      have hi' : ∃ τ : V → Option C, (gone τ).card ≤ i ∧ proper G τ := ⟨σ, hc, hσ⟩
      simp [lost, hi', hj]
    · by_cases hj : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper G τ <;>
        simp [lost, hi, hj]
  exact sub_le_sub_left hLost 1

theorem pivot (j : ℕ) :
    ((j:ℝ)+1) • (win C (j+1) - win C j) ≤ (∑ v : V, live C v j) := by
  intro G
  rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Finset.sum_apply]
  have h0 (v : V) : 0 ≤ live C v j G := by unfold live; split <;> norm_num
  have hn := sum_nonneg (s := univ) (fun v _ => h0 v)
  by_cases h : win C (j+1) G ≤ win C j G
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h)).trans hn
  have hh : (lost C (j+1) G = 0) ∧ (lost C j G = 1) := by
    simp only [win,Pi.sub_apply,Pi.one_apply,lost] at h ⊢
    split_ifs at * <;> norm_num at *
  have he : ∃ σ : V → Option C, (gone σ).card ≤ j+1 ∧ proper G σ := by
    by_contra h'
    have hx := hh.1
    rw [lost,ite_eq_right h'] at hx
    norm_num at hx
  obtain ⟨σ,hc,hσ⟩ := he
  have hcard : (gone σ).card = j+1 := by
    by_contra h'
    have hx := hh.2
    have hi : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper G τ := ⟨σ,by omega,hσ⟩
    rw [lost,ite_eq_left hi] at hx
    norm_num at hx
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (gone σ))
    (f := fun v => live C v j G) (fun v _ _ => h0 v))
  have hv (v : V) (h : v ∈ gone σ) : live C v j G = 1 := by
    have hz : σ v = none := by simpa [gone] using h
    have he' : (base C v j G).Nonempty := ⟨σ,hz,hc,hσ⟩
    unfold live
    rw [ite_eq_left he']
  rw [sum_congr rfl hv,sum_const,hcard,nsmul_eq_mul]
  simp [win,hh.1,hh.2]

variable [DecidableEq V] [Nontrivial V]

theorem shrinking (j : ℕ) : (draw V).L (win C j) ≤ win C j := by
  intro G
  have he (x y : V) : win C j (edge x y G) ≤ win C j G := by
    have hLost : lost C j G ≤ lost C j (edge x y G) := by
      by_cases he : ∃ σ : V → Option C, (gone σ).card ≤ j ∧ proper (edge x y G) σ
      · obtain ⟨σ, hc, hσ⟩ := he
        have he' : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper (edge x y G) τ :=
          ⟨σ, hc, hσ⟩
        have hg : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper G τ :=
          ⟨σ, hc, ((proper_edge _ _ _ _).mp hσ).1⟩
        simp [lost, he', hg]
      · by_cases hg : ∃ τ : V → Option C, (gone τ).card ≤ j ∧ proper G τ <;>
          simp [lost, he, hg]
    exact sub_le_sub_left hLost 1
  exact (Probe.mono (Probe.uniform V) (g := fun _ => win C j G)
    (fun x => (Probe.mono (off x) (g := fun _ => win C j G) (he x)).trans_eq
      (Probe.avg_const _ _))).trans_eq (Probe.avg_const _ _)

theorem prescribed_sum (j r : ℕ) :
    ((j:ℝ)+1) • (H (draw V) (win C (j+1)) r - win C j) ≤
    ∑ v : V, lost C j * H (draw V) (live C v j) r := by
  intro G
  have h := plain_mono (draw V) r (pivot C j) G
  rw [map_smul,map_sub,map_sum,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul] at h
  rw [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Finset.sum_apply]
  have he : lost C j G = 0 ∨ lost C j G = 1 := by unfold lost; split <;> simp
  simp only [Pi.mul_apply,win,Pi.sub_apply,Pi.one_apply] at *
  rcases he with hz|hz
  · rw [hz,sub_zero]
    simp only [zero_mul,sum_const_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (H_le _ _ (win_high C _) _ _))
  · simp only [hz,one_mul]
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sub_le_sub_left
    have hh := H_anti (draw V) _ (shrinking C j) (Nat.zero_le r) G
    simpa only [win,H,pow_zero,_root_.one_apply_eq_self,Pi.sub_apply,Pi.one_apply,hz] using hh
end Response.ER.Delay
