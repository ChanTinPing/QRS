module

public import Response.SAT.GRef
public import Response.SAT.GPacket
public import Response.SAT.GIsum
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (Law)
variable {ρ : Law} {ν : ChannelLaw}

theorem packet_sum (hr : Regular ρ) {z : Node × Node} (hx : ok z.1) (hy : ok z.2) :
    HasSum (fun i => packet ρ i z) (ref ρ z.1 z.2) := by
  obtain ⟨hu,hv,ha⟩ := atNode_eq hx
  obtain ⟨hu',hv',ha'⟩ := atNode_eq hy
  have hh := (core_series hr (fun _ => 1) (atNode z.1) (atNode z.2)).mul_left
    (amp z.1*amp z.2)
  simp only [K,one_mul,div_one] at hh
  apply hh.congr_fun
  intro i
  simp only [packet,shape,basis,hu,hu',hv,hv',ha,ha',div_one]
  ring

theorem ref_total (hr : Regular ρ) (hn : Calibrated ρ ν) :
    Integrable (Function.uncurry (ref ρ)) ((cloud ν).prod (cloud ν)) ∧
    (∫ z, ref ρ z.1 z.2 ∂(cloud ν).prod (cloud ν)) = gap (End.full ρ) ν := by
  have hh : ∀ᵐ z ∂(cloud ν).prod (cloud ν), ok z.1 ∧ ok z.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ok_ae hr hn)).and
      (Measure.quasiMeasurePreserving_snd.ae (ok_ae hr hn))
  refine integrate_series (packet ρ) (Function.uncurry (ref ρ))
    (fun i => packet_int i ρ ν) ?_ (hh.mono fun _ hz => packet_sum hr hz.1 hz.2) ?_
  · intro i
    filter_upwards [hh] with z hz
    exact mul_nonneg (mul_nonneg (by unfold size; positivity)
      (Disk.Geo.moment_nn ρ (i.2+1))) (mul_nonneg
        (shape_mem i hz.1.1).1 (shape_mem i hz.2.1).1)
  have he := End.full_cal ρ
  exact (gram (he.interior hr) (hn.interior hr) he hn).congr_fun fun i => packet_mean hn i

end Response.SAT.Frame
#print axioms Response.SAT.Frame.ref_total