module

public import BookPrivateCavitySameMStaticTrueDegreeAuxOverlapRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants
open scoped BigOperators Classical
noncomputable section

theorem degree_aux_overlap_layer_mass {ι : Type*} (A : Finset ι) (F : ι→Finset Edge)
    (matchCount : ι→ℕ) (G : Finset Edge) (v k N j : ℕ) (hj : j≤v)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1) (hN : 0<N)
    (hG : G.card=k) (hF : ∀ f∈A,(F f).card=k)
    (hC : ∀ f∈A,(G∩F f).card≤2*matchCount f)
    (hA : (A.filter fun f=>matchCount f=j).card≤(v+1)^(2*j)*N^(v-j)) :
    (∑ f∈A.filter (fun f=>matchCount f=j),p^((G∪F f).card:ℝ)) ≤
      (N:ℝ)^v*p^((2*k:ℕ):ℝ)*(((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))^j := by
  classical
  let C := A.filter fun f=>matchCount f=j
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have hh (f : ι) (hf : f∈C) : p^((G∪F f).card:ℝ)≤p^(2*(k:ℝ)-2*(j:ℝ)) := by
    obtain ⟨hfA,hfj⟩ := mem_filter.mp hf
    have hI := hC f hfA
    change matchCount f=j at hfj
    rw [hfj] at hI
    have hU : ((G∪F f).card:ℝ)+((G∩F f).card:ℝ)=2*(k:ℝ) := by
      have h:=card_union_add_card_inter G (F f)
      rw [hG,hF f hfA] at h
      have hh : ((G∪F f).card:ℝ)+((G∩F f).card:ℝ)=(k:ℝ)+(k:ℝ) := by exact_mod_cast h
      linarith only [hh]
    have hI' : ((G∩F f).card:ℝ)≤2*(j:ℝ) := by exact_mod_cast hI
    exact Real.rpow_le_rpow_of_exponent_ge hp hp1 (by linarith only [hU,hI'])
  calc
    _ ≤ ∑ _f∈C,p^(2*(k:ℝ)-2*(j:ℝ)) := sum_le_sum hh
    _ = (C.card:ℝ)*p^(2*(k:ℝ)-2*(j:ℝ)) := by simp
    _ ≤ (((v+1)^(2*j)*N^(v-j):ℕ):ℝ)*p^(2*(k:ℝ)-2*(j:ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
    _ = _ := by
      have hV : v-j+j=v := Nat.sub_add_cancel hj
      have hv : (N:ℝ)^(v-j)*(N:ℝ)^j=(N:ℝ)^v := by rw [←pow_add,hV]
      push_cast
      rw [div_pow,mul_pow,←pow_mul,←pow_mul,Real.rpow_sub hp]
      rw [show 2*(k:ℝ)=((2*k:ℕ):ℝ) by push_cast; ring]
      rw [show 2*(j:ℝ)=((2*j:ℕ):ℝ) by push_cast; ring]
      simp only [Real.rpow_natCast,←mul_div_assoc]
      apply (div_eq_div_iff (pow_pos hp _).ne' (mul_pos (pow_pos hNr _) (pow_pos hp _)).ne').mpr
      calc
        _ = ((↑v+1:ℝ)^(2*j))*(((N:ℝ)^(v-j))*((N:ℝ)^j))*p^(2*k)*p^(2*j) := by ring
        _ = _ := by rw [hv]; ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
