module

public import BookPrivateCavitySameMStaticTrueDegreeAuxOverlapWeights
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem degreeAux_shiftedGeom_le {b : ℝ} (h0 : 0≤b) (h1 : b≤1/2) (v : ℕ) :
    (∑ j∈range v,b^(j+1))≤2*b := by
  induction v with
  | zero => simp; positivity
  | succ v ih =>
    rw [sum_range_succ']
    have hEq : (∑ j∈range v,b^(j+1+1))=b*(∑ j∈range v,b^(j+1)) := by
      simp [pow_succ',mul_sum]
    rw [hEq,zero_add,pow_one]
    have h := mul_le_mul_of_nonneg_left ih h0
    nlinarith only [h,mul_nonneg h0 (show 0≤1-2*b by linarith)]

set_option maxHeartbeats 550000 in
theorem degree_aux_overlap_weight_sum {ι : Type*} (A : Finset ι) (F : ι→Finset Edge)
    (v k N : ℕ) (p : ℝ) (hp : 0<p) (hp1 : p≤1) (hN : 0<N)
    (m : ι→ι→ℕ)
    (hF : ∀ f∈A,(F f).card=k)
    (hC : ∀ f∈A,∀ g∈A,(F f∩F g).card≤2*m f g ∧ m f g≤v)
    (hA : ∀ f∈A,∀ j≤v,(A.filter fun g=>m f g=j).card≤(v+1)^(2*j)*N^(v-j))
    (hb : (((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))≤1/2) :
    let ν := (A.card:ℝ)*p^(k:ℝ)
    let b := (((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))
    (∑ f∈A,∑ g∈A,p^((F f∪F g).card:ℝ))≤ν^2+(A.card:ℝ)*(N:ℝ)^v*p^((2*k:ℕ):ℝ)*(2*b) := by
  intro ν b
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hRow (f : ι) (hf : f∈A) : (∑ g∈A,p^((F f∪F g).card:ℝ))≤
      (A.card:ℝ)*p^((2*k:ℕ):ℝ)+(N:ℝ)^v*p^((2*k:ℕ):ℝ)*(2*b) := by
    have hSub : (↑A : Set ι).MapsTo (m f) (↑(range (v+1)) : Set ℕ) :=
      fun g hg=>mem_range.mpr (Nat.lt_succ_of_le (hC f hf g hg).2)
    rw [←sum_fiberwise_of_maps_to hSub, sum_range_succ']
    have hZero : (∑ g∈A.filter (fun g=>m f g=0),p^((F f∪F g).card:ℝ))
        ≤(A.card:ℝ)*p^((2*k:ℕ):ℝ) := by
      have he (g : ι) (hg : g∈A.filter (fun g=>m f g=0)) :
          (F f∪F g).card=2*k := by
        obtain ⟨hgA,hg0⟩ := mem_filter.mp hg
        have hInter := (hC f hf g hgA).1
        change m f g=0 at hg0
        rw [hg0,mul_zero] at hInter
        have hu := card_union_add_card_inter (F f) (F g)
        rw [hF f hf,hF g hgA] at hu
        omega
      calc
        _ = ∑ _g∈A.filter (fun g=>m f g=0),p^((2*k:ℕ):ℝ) := sum_congr rfl fun g hg=>by rw [he g hg]
        _ ≤ _ := by
          simp only [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_le A _) (by positivity)
    have hRest : (∑ j∈range v,∑ g∈A.filter (fun g=>m f g=j+1),p^((F f∪F g).card:ℝ))
        ≤(N:ℝ)^v*p^((2*k:ℕ):ℝ)*(2*b) := by
      calc
        _ ≤ ∑ j∈range v,(N:ℝ)^v*p^((2*k:ℕ):ℝ)*b^(j+1) := by
          apply sum_le_sum
          intro j hj
          have hj' : j+1≤v := Nat.succ_le_of_lt (mem_range.mp hj)
          exact degree_aux_overlap_layer_mass A F (m f) (F f) v k N (j+1) hj' p hp hp1 hN
            (hF f hf) hF (fun g hg=>(hC f hf g hg).1) (hA f hf _ hj')
        _ = ((N:ℝ)^v*p^((2*k:ℕ):ℝ))*(∑ j∈range v,b^(j+1)) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (degreeAux_shiftedGeom_le hb0 hb v) (by positivity)
    linarith only [hZero,hRest]
  calc
    _ ≤ ∑ _f∈A,((A.card:ℝ)*p^((2*k:ℕ):ℝ)+(N:ℝ)^v*p^((2*k:ℕ):ℝ)*(2*b)) := sum_le_sum hRow
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul]
      dsimp [ν]
      rw [show ((2*k:ℕ):ℝ)=(k:ℝ)+(k:ℝ) by push_cast; ring, Real.rpow_add hp]
      ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
