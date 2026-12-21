module

public import ZigzagProfileUnit
public import ZigzagProfileTop
@[expose] public section

/-! Discharge all six numerical profile conditions from a common
rounded saddle and the actual residual first moment. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {V : Block n} {P : Finset (Block n)}
variable {f : ℕ → ℕ} {y : ℝ} {upper : Bool}

theorem assemble (hs : ScaleFits b V.card)
    (hp : Parameters n b V.card (removedGap b V.card k) upper)
    (hk : 0 < k) (hx : 0 < V.card) (hy : critical b V.card k y)
    (hf : Shape b V.card k y f) (hk' : 200*(b:ℝ)^2 ≤ k)
    (hd : -0.008*(V.card:ℝ) ≤ logMass b V.card f)
    (ht : P ∈ parts V b k) (hm : ∀ i ∈ Ico 1 b, multiplicity P i = f i)
    (hw : Witness.Shape P (b-1) (slack b)) :
    Witness.Profile P (b-1) upper := by
  have hb := hs.size
  cases b with
  | zero => omega
  | succ c =>
    have hc : 6000 ≤ c := by omega
    have ha : avg c y = removedGap (c+1) V.card k := by
      rw [avg_eq (by omega),gap_eq (by omega) hy,removedGap]
      ring
    rw [← ha] at hp
    have hr := point_ratio hc hk ha hp.high
    have hu (A : Block n) (hA : A ∈ P) := hp.unit hs
      (mem_Ico.mp (class_range ht A hA)).1 (hw.cap A hA) (hw.gap A hA)
    rw [Nat.succ_sub_one]
    refine ⟨by rwa [exact_points ht],hw.cap,fun A hA => (hu A hA).1,?_,?_,?_,?_⟩
    · rwa [exact_points ht,exact_mass ht hm]
    · rw [exact_points ht]
      exact top_points hc hp hr hf hm
    · rw [exact_points ht]
      exact fun A hA => (hu A hA).2.2
    rw [exact_points ht]
    exact bill_bound hc hp.low hp.high hf hk' hr (class_range ht) hm (fun A hA => (hu A hA).2.1)

#print axioms assemble
end Response.Zigzag.Replica.Profile
