module

public import Response.SAT.Twin
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (Law)
variable {ρ σ τ : Law} {M N A B C D : ChannelLaw}

theorem merge_safe (ha : Calibrated σ A) (hb : Calibrated τ B)
    (hs : safe σ) (ht : safe τ) : SafeArm (merge A B) :=
  (ha.push hb mult_cont mult_affine).safe (hs.mult_push ht)

def place (hr : Regular ρ) (hs : safe σ) (ha : Calibrated σ A) (hm : calibrated ρ M) :
    Bool → Twin
  | true => ⟨merge A M,A,merge_safe ha hm hs hr.avoid_safe,ha.safe hs⟩
  | false => ⟨A,merge A M,ha.safe hs,merge_safe ha hm hs hr.avoid_safe⟩

def stamp (hr : Regular ρ) (hs : safe σ) (ha : Calibrated σ A)
    (hm : calibrated ρ M) (hn : calibrated ρ N) (i : Bool) : Stamp :=
  ⟨place hr hs ha hn i,place hr hs ha hm i,by
    cases i
    · exact ⟨_,_,ha,ha.push hn mult_cont mult_affine,ha,ha.push hm mult_cont mult_affine⟩
    exact ⟨_,_,ha.push hn mult_cont mult_affine,ha,ha.push hm mult_cont mult_affine,ha⟩⟩

theorem move (A B C : ChannelLaw) : merge (merge A C) B = merge (merge A B) C := by
  rw [merge_assoc,merge_comm C B,← merge_assoc]

theorem placements (hr : Regular ρ) (hs : safe σ) (ht : safe τ)
    (ha : Calibrated σ A) (hb : Calibrated τ B)
    (hc : calibrated ρ C) (hd : calibrated ρ D) :
    (∑ i, ∑ j, double (place hr hs ha hc i) (place hr ht hb hd j)) =
      2*(seriesFee (merge A B) (merge (merge (merge A B) C) D) +
        seriesFee (merge (merge A B) C) (merge (merge A B) D)) := by
  have he := ha.push hb mult_cont mult_affine
  have hz := hs.mult_push ht
  have h₁ : SafeArm (merge (merge A B) C) := merge_safe he hc hz hr.avoid_safe
  have h₂ : SafeArm (merge (merge A B) D) := merge_safe he hd hz hr.avoid_safe
  have h₃ : SafeArm (merge (merge (merge A B) C) D) := merge_safe (he.push hc mult_cont mult_affine) hd
    (hz.mult_push hr.avoid_safe) hr.avoid_safe
  have h₀ : SafeArm (merge A B) := he.safe hz
  simp only [Fintype.sum_bool,double,place,← merge_assoc,move A B C]
  rw [series_sym h₃ h₀,series_sym h₂ h₁]
  ring

theorem join_marks (hr : Regular ρ) (hs : safe σ) (ht : safe τ)
    (ha : Calibrated σ A) (hb : Calibrated τ B)
    (hm : calibrated ρ M) (hn : calibrated ρ N) (d : ℝ) :
    marked (sign d) (sign d) (laws (stamp hr hs ha hm hn)) (laws (stamp hr ht hb hm hn)) =
      secondMark d M N (merge A B) := by
  rw [marked_eq]
  simp only [positive,varied,stamp,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    placements,secondMark,rate]
  ring
end Response.SAT.Reflection
#print axioms Response.SAT.Reflection.join_marks
