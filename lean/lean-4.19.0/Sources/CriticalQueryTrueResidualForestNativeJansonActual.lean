module

public import CriticalQueryTrueResidualForestNativeCyclePair
public import CriticalQueryTrueResidualForestAbsenceExponential
public import CriticalQueryTrueResidualForestRelativeJanson
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestChordlessCycleSupport (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ m,3≤m+1 ∧ ∃ e : Fin (m+1)↪V,
    (∀ i,G.Adj (e i) (e (i+1))) ∧
    (∀ i j,G.Adj (e i) (e j)→j=i+1 ∨ j=i-1) ∧
    univ.image e=C

theorem forest_true_core_relative_poisson_absence (G : SimpleGraph V)
    (S : Finset (Finset V)) (M : ℕ) (q B C0 nu : ℝ)
    (hq : 0≤q) (hq1 : q<1) (hB : 0≤B) (hC0 : 0≤C0) (hν : 0≤nu) (hν1 : nu<1)
    (hG : ∀ F∈S,forestChordlessCycleSupport G F)
    (hM : ∀ F∈S,F.card≤M)
    (hShort : ∀ x y : V,x≠y→forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) 2 x≤B)
    (hLong : ∀ x y : V,∀ j≥2,q^j*
      forestKernelIterate univ (forestAdjMatrix G) (forestPointAtom y) (j+1) x≤C0*nu^(j+1))
    (hSmall : ∀ F∈S,2*(F.card:ℝ)^2*(q*B+C0/(1-nu))<1) :
    let p := fun F : Finset V=>q^F.card
    let W := fun F : Finset V=>2*(F.card:ℝ)^2*(q*B+C0/(1-nu))
    let μ := ∑ F∈S,p F
    let V0 := ∑ F∈S,(p F)^2/(1-p F)
    let J := ∑ F∈S,(p F/(1-p F))*(W F/(1-W F))
    let P := bitField q hq hq1.le
    Real.exp (-μ-V0)≤eventProb P (avoids (fun F=>allPresent F) S) ∧
      eventProb P (avoids (fun F=>allPresent F) S)≤Real.exp (-μ+J) := by
  classical
  let p := fun F : Finset V=>q^F.card
  let W := fun F : Finset V=>2*(F.card:ℝ)^2*(q*B+C0/(1-nu))
  let D := fun F : Finset V=>(S.erase F).filter (fun J=>¬Disjoint F J)
  have hn (F : Finset V) (hF : F∈S) : 3≤F.card := by
    obtain ⟨m,hm,e,_,_,he⟩ := hG F hF
    rw [←he,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
    exact hm
  have hp (F : Finset V) (hF : F∈S) : p F<1 :=
    pow_lt_one₀ hq hq1 (by have := hn F hF; omega)
  have hRaw (F : Finset V) (hF : F∈S) : forestCycleSupport G F := by
    obtain ⟨m,hm,e,hA,_,he⟩ := hG F hF
    exact ⟨m,hm,e,e.injective,hA,he⟩
  have hO (F : Finset V) (hF : F∈S) :
      (∑ J∈D F,q^(J\F).card)≤W F/(1-W F) := by
    obtain ⟨m,hm,e,hA,hE,he⟩ := hG F hF
    have hh : (∑ J∈D F,q^(J\F).card)=(∑ J∈D F,q^(J\(univ.image e)).card) :=
      sum_congr rfl (fun _ _=>by rw [he])
    rw [hh]
    refine forest_intersecting_raw_cycle_overlap_budget G e hE (D F) q hq
      (fun J hJ=>hRaw J (mem_erase.mp (mem_filter.mp hJ).1).2)
      (fun J hJ=>hM J (mem_erase.mp (mem_filter.mp hJ).1).2) ?_ ?_ (W F) ?_ (hSmall F hF)
    · intro J hJ
      rw [he,disjoint_comm]
      exact (mem_filter.mp hJ).2
    · intro J hJ
      rw [he]
      exact (mem_erase.mp (mem_filter.mp hJ).1).1
    · have hN : F.card=m+1 := by rw [←he,card_image_of_injective _ e.injective,card_univ,Fintype.card_fin]
      unfold W
      rw [hN,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact forest_physical_ear_weights_sum (M:=M+1) _ e q B C0 nu hq hB hC0 hν hν1
        (fun x y hxy=>hShort _ _ (fun hh=>hxy (e.injective hh))) (fun _ _ _=>hLong _ _ _)
  have hJ (F : Finset V) (hF : F∈S) :
      (∑ J∈D F,q^(F∪J).card/(1-p F))≤(p F/(1-p F))*(W F/(1-W F)) := by
    have he (J : Finset V) : q^(F∪J).card/(1-p F)=(p F/(1-p F))*q^(J\F).card := by
      have hCard : (F∪J).card=F.card+(J\F).card := by
        have hd : Disjoint F (J\F) := disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
        rw [←card_union_of_disjoint hd]
        simp
      rw [hCard,pow_add]
      unfold p
      ring
    simp_rw [he,←mul_sum]
    exact mul_le_mul_of_nonneg_left (hO F hF) (div_nonneg (pow_nonneg hq _) (sub_nonneg.mpr (hp F hF).le))
  have hExp := forest_absence_product_exponential S p hp
  have hJa := forest_bitfield_relative_janson S id q hq hq1 (fun F hF=>show 0<F.card from (show 0<3 by decide).trans_le (hn F hF))
  dsimp only [id] at hJa
  constructor
  · exact hExp.1.trans hJa.1
  · refine hJa.2.trans ?_
    rw [Real.exp_add]
    have hJJ := sum_le_sum hJ
    have hPP := hExp.2
    exact mul_le_mul hPP (Real.exp_le_exp.mpr hJJ) (Real.exp_nonneg _)
      (Real.exp_nonneg _)

#print axioms forest_true_core_relative_poisson_absence
end
end JSP960.CriticalQuery.FixedSample
