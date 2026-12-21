module

public import SATDotRayLimit
@[expose] public section

noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Flux
open Finset Filter Topology
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
set_option maxHeartbeats 800000
variable {S T : ℝ} {μ : ChannelLaw}

theorem sum_short {k : ℕ} (hk : 26 ≤ k) (f : Vec) :
    (∑ s ∈ range k, ∑ t ∈ range k, if 96 ≤ s ∧ t < 26 then f s t else 0) =
      ∑ s ∈ Ico 96 k, ∑ t ∈ range 26, f s t := by
  rw [←sum_subset (f := fun s => ∑ t ∈ range k, if 96 ≤ s ∧ t < 26 then f s t else 0)
    (show Ico 96 k ⊆ range k from fun i hi => mem_range.mpr (mem_Ico.mp hi).2)]
  · refine sum_congr rfl ?_
    intro i hi
    rw [←sum_subset (f := fun j => if 96 ≤ i ∧ j < 26 then f i j else 0) (range_mono hk)]
    · exact sum_congr rfl fun j hj => ite_eq_left ⟨(mem_Ico.mp hi).1,mem_range.mp hj⟩
    · intro j _ hj
      exact ite_eq_right (fun h => hj (mem_range.mpr h.2))
  · intro i hi hn
    exact sum_eq_zero fun j _ => ite_eq_right (fun h => hn (mem_Ico.mpr ⟨h.1,mem_range.mp hi⟩))

theorem sum_long (k : ℕ) (f : Vec) :
    (∑ s ∈ range k, ∑ t ∈ range k, if 26 ≤ t then f s t else 0) =
      ∑ s ∈ range k, ∑ t ∈ Ico 26 k, f s t := by
  refine sum_congr rfl ?_
  intro s _
  rw [←sum_filter]
  congr 1
  ext t
  simp [and_comm]

def response (μ : ChannelLaw) : Vec := jointDefect prior μ
def gainRow (μ : ChannelLaw) : Vec := fun s t => Arms.negRead μ (s+2) t

theorem full_rows (hc : Calibrated prior μ) : FullRows (response μ) (gainRow μ) :=
  fun s t => Arms.negRead_eq hc s t

theorem y_read (μ : ChannelLaw) (s t : ℕ) : Arms.y μ (s+2) t = response μ s t := by
  simp only [Arms.y,response,Nat.add_sub_cancel]
theorem w_read (s : ℕ) : Arms.negWeight (s+2) = weight s := by
  unfold Arms.negWeight weight
  push_cast
  ring

theorem cost_cross (μ : ChannelLaw) {k : ℕ} (hk : 26 ≤ k) :
    readFull k k (joint (response μ)) (gainRow μ) =
      Arms.crossS μ (k+2) + Arms.crossT μ (k+2) k := by
  rw [Arms.crossS,Arms.crossT,←sum_Ico_add' (fun s => ∑ t ∈ range 26, Arms.cross μ s t) 96 k 2,
    ←sum_Ico_add' (fun s => ∑ t ∈ Ico 26 k, Arms.cross μ s t) 0 k 2,Nat.Ico_zero_eq_range]
  simp only [readFull,joint,add_mul,add_div,sum_add_distrib,short,long,ite_mul,zero_mul,ite_div,
    zero_div,Arms.cross,y_read,w_read,gainRow]
  exact congrArg₂ (·+·) (sum_short hk _) (sum_long k _)

theorem cost_mass (μ : ChannelLaw) {k : ℕ} (hk : 26 ≤ k) :
    energy k k (short (response μ)) = Arms.shortMass μ (k+2) := by
  rw [Arms.shortMass,←sum_Ico_add' (fun s => ∑ t ∈ range 26, Arms.squared μ s t) 96 k 2]
  simp only [energy,short,ite_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    ite_div,zero_div,Arms.squared,y_read,w_read]
  exact sum_short hk _

theorem actual_negative (hc : Calibrated prior μ)
    (hS : 0 ≤ S) (hT : 0 ≤ T)
    (es : ∀ k, energy k k (short (response μ)) ≤ S^2)
    (et : ∀ k, energy k k (long (response μ)) ≤ T^2) :
    ∀ᶠ k in atTop, readFull k k (response μ) (gainRow μ) ≤
      charge 96 26 (response μ) (response μ) +
        0.095*S^2 + 0.00000553 + (S+T)*(0.008634*S+0.039045*T) := by
  have haj : ∀ᶠ k in atTop, readFull k k (joint (response μ)) (gainRow μ) ≤
       (0.095*S^2+0.00000553)/2 := by
    filter_upwards [eventually_ge_atTop 400] with k hk
    have he := es k
    rw [cost_mass μ (by omega)] at he
    rw [cost_cross μ (by omega)]
    have h := Arms.slit_actual hc (M:=k+2) (N:=k) (by omega) (by omega)
    linarith only [he,h]
  filter_upwards [signed_price (full_rows hc) hS hT es et haj] with k hk
  unfold bill at hk
  linarith only [hk]

#print axioms actual_negative
end Response.SATSign.Middle.NorthFinite.Atom.Flux

