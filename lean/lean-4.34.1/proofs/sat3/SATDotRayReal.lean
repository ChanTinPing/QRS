module

public import Response.SAT.Blocks
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection.Ray
open ER (Law)
open Disk

set_option maxHeartbeats 2000000

variable {ρ σ τ : Law} {M N A B : ChannelLaw}

def pureArm (M : ChannelLaw) := stepLaw M 0

@[simp] theorem pure_merge (M A : ChannelLaw) : merge (pureArm M) A = A := by
  apply mixed_ext
  intro i j
  rw [merge,mult_mixed,pureArm,step_moment,pow_zero,one_mul]

@[simp] theorem merge_pure (M A : ChannelLaw) : merge A (pureArm M) = A := by
  rw [merge_comm,pure_merge]

def P (M N A B : ChannelLaw) :=
  seriesFee (merge A N) (merge B N) - seriesFee (merge A N) (merge B M) -
  seriesFee (merge A M) (merge B N) + seriesFee (merge A M) (merge B M)

def R (M N A B : ChannelLaw) :=
  seriesFee (merge (merge A N) N) B - seriesFee (merge (merge A N) M) B -
  seriesFee (merge (merge A M) N) B + seriesFee (merge (merge A M) M) B

def Q (M N A : ChannelLaw) := secondMark 1 M N A / 2

theorem Xsym (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B) :
    P M N B A = P M N A B := by
  have h₁ := merge_safe ha hn hs hr.avoid_safe
  have h₂ := merge_safe ha hm hs hr.avoid_safe
  have h₃ := merge_safe hb hn ht hr.avoid_safe
  have h₄ := merge_safe hb hm ht hr.avoid_safe
  rw [P,P,series_sym h₃ h₁,series_sym h₄ h₁,series_sym h₃ h₂,series_sym h₄ h₂]
  ring

theorem sum_Q (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) :
    Q M N A = P M N A A + R M N A A := by
  have h₁ := merge_safe (ha.push hn mult_cont mult_affine) hn
    (hs.mult_push hr.avoid_safe) hr.avoid_safe
  have h₂ := merge_safe (ha.push hn mult_cont mult_affine) hm
    (hs.mult_push hr.avoid_safe) hr.avoid_safe
  have h₃ := merge_safe (ha.push hm mult_cont mult_affine) hn
    (hs.mult_push hr.avoid_safe) hr.avoid_safe
  have h₄ := merge_safe (ha.push hm mult_cont mult_affine) hm
    (hs.mult_push hr.avoid_safe) hr.avoid_safe
  change SafeArm (merge (merge A N) N) at h₁
  change SafeArm (merge (merge A N) M) at h₂
  change SafeArm (merge (merge A M) N) at h₃
  change SafeArm (merge (merge A M) M) at h₄
  have h₀ := ha.safe hs
  unfold Q P R secondMark rate
  rw [series_sym h₁ h₀,series_sym h₂ h₀,series_sym h₃ h₀,series_sym h₄ h₀]
  ring

def xstamp (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) : Stamp :=
  ⟨⟨merge A N,pureArm M,merge_safe ha hn hs hr.avoid_safe,(hm.step 0).safe (hr.safe_branch 0)⟩,
   ⟨merge A M,pureArm M,merge_safe ha hm hs hr.avoid_safe,(hm.step 0).safe (hr.safe_branch 0)⟩,
   _,_,ha.push hn mult_cont mult_affine,hm.step 0,ha.push hm mult_cont mult_affine,hm.step 0⟩

def ystamp (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) : Stamp :=
  ⟨⟨A,N,ha.safe hs,hn.safe hr.avoid_safe⟩,
   ⟨A,M,ha.safe hs,hm.safe hr.avoid_safe⟩,_,_,ha,hn,ha,hm⟩

theorem xx (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B) :
    positive (xstamp hr hm hn hs ha) (xstamp hr hm hn ht hb) = P M N A B := by
  simp only [positive,varied,double,xstamp,pure_merge,merge_pure,P]

theorem xy (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B) :
    positive (xstamp hr hm hn hs ha) (ystamp hr hm hn ht hb) = R M N A B := by
  simp only [positive,varied,double,xstamp,ystamp,pure_merge,R]

theorem yy (hr : Regular ρ) (hm : calibrated ρ M) (hn : calibrated ρ N)
    (hs : safe σ) (ha : Calibrated σ A) (ht : safe τ) (hb : Calibrated τ B) :
    positive (ystamp hr hm hn hs ha) (ystamp hr hm hn ht hb) = P M N A B := by
  simp only [positive,varied,double,ystamp,P,merge_comm M B,merge_comm N B]
  ring

theorem sym (a b : Stamp) : positive a b = positive b a := by
  have h (x y : Twin) : energy x.law y.law = energy y.law x.law := by
    unfold energy
    rw [← integral_prod_swap (μ := x.law) (ν := y.law)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => field_sym p.2 p.1)
  rw [positive,positive,vary a.same b.same,vary b.same a.same,
    h a.first b.first,h a.first b.last,h a.last b.first,h a.last b.last]
  ring

theorem stamp_pos {ι : Type} [Fintype ι] (a : ι → Stamp) :
    Positive (fun i j => positive (a i) (a j)) := by
  let f := fun i (b : Bool) => (chosen (a i) b).law
  have (i) (b) : IsProbabilityMeasure (f i b) := inferInstanceAs (IsProbabilityMeasure (chosen (a i) b).law)
  have h := marked_pos f (fun _ b => if b then 1 else -1)
    (fun i b => (chosen (a i) b).sound)
  intro c
  have e (i j : ι) : marked (fun b : Bool => if b then 1 else -1)
      (fun b : Bool => if b then 1 else -1) (f i) (f j) = positive (a i) (a j) := by
    rw [positive,vary (a i).same (a j).same]
    simp only [marked,Fintype.sum_bool,f,chosen,ite_true,Bool.false_eq_true,ite_false]
    ring
  simpa only [e] using h c

#print axioms stamp_pos
end Response.SAT.Reflection.Ray
