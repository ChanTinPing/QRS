module

public import CriticalQueryTrueResidualForestNativeCoreHoleMap
public import CriticalQueryTrueResidualForestRetainedCycleExact
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_true_force_sites_exact (U K : Finset V) (k : ℕ)
    (hKU : K⊆U) (hkK : K.card≤k) (hkU : k≤U.card) (f : Finset V → ℝ) :
    sliceMean U k (fun S=>if K⊆S then f (S\K) else 0) =
      ((k.descFactorial K.card:ℕ):ℝ)/(U.card.descFactorial K.card:ℝ) *
      sliceMean (U\K) (k-K.card) f := by
  classical
  have hC : k-K.card≤(U\K).card := by rw [card_sdiff_of_subset hKU]; omega
  have he (S : Finset V) : K⊆S ↔ S∩K=K := by rw [inter_comm]; exact inter_eq_left.symm
  simp_rw [he]
  rw [sliceMean_batch U K K k hKU (Subset.rfl) hkK hkU hC]
  have h := forest_slice_exact_retention U K k hKU hkK hkU
  simp_rw [he] at h
  rw [sliceMean_batch U K K k hKU (Subset.rfl) hkK hkU hC (fun _=>(1:ℝ)),sliceMean_one _ _ hC,mul_one] at h
  rw [h]

theorem forest_seeded_trace_atom_exact (U K B H : Finset V) (k : ℕ)
    (hKU : K⊆U) (hKH : K⊆H) (hHB : H⊆B) (hkK : K.card≤k) (hkU : k≤U.card)
    (f : Finset V → ℝ) :
    sliceMean U k (fun S=>if K⊆S ∧ S∩B=H then f (S\B) else 0) =
      ((k.descFactorial K.card:ℕ):ℝ)/(U.card.descFactorial K.card:ℝ) *
      sliceMean (U\K) (k-K.card) (fun S=>if S∩(B\K)=H\K then f (S\(B\K)) else 0) := by
  classical
  have hKB := hKH.trans hHB
  rw [←forest_true_force_sites_exact U K k hKU hkK hkU]
  congr 1
  funext S
  by_cases hK : K⊆S
  · have h1 : (S\K)\(B\K)=S\B := by
      ext v
      simp only [mem_sdiff]
      by_cases A : v∈K
      · have c := hKB A
        simp [A,c]
      · simp [A]
    have h2 : (S\K)∩(B\K)=H\K ↔ S∩B=H := by
      constructor
      · intro he
        ext v
        by_cases hv : v∈K
        · simp [hK hv,hKB hv,hKH hv]
        · have hh := congrArg (fun A : Finset V=>v∈A) he
          simpa [hv] using hh
      · intro he
        ext v
        have hh := congrArg (fun A : Finset V=>v∈A) he
        simp only [mem_inter,mem_sdiff] at hh ⊢
        by_cases hv : v∈K <;> simp [hv,←hh]
    simp [hK,h1,h2]
  · simp [hK]

variable [Fintype V]

theorem forest_seeded_trace_absence_exact (U B H : Finset V) (k : ℕ)
    (hHB : H⊆B) (hBU : B⊆U)
    (hkH : H.card≤k) (hkU : k≤U.card) (hkR : k-H.card≤(U\B).card)
    (F : Finset (Finset V)) :
    let f := forestSliceNoCore F
    sliceMean U k (fun S=>if S∩B=H then f (S\B) else 0) =
      (((U\B).powersetCard (k-H.card)).card:ℝ)/(U.powersetCard k).card *
      sliceMean (U\B) (k-H.card) f := by
  exact sliceMean_batch U B H k hBU hHB hkH hkU hkR _

#print axioms forest_true_force_sites_exact
#print axioms forest_seeded_trace_atom_exact
#print axioms forest_seeded_trace_absence_exact
end
end JSP960.CriticalQuery.FixedSample
