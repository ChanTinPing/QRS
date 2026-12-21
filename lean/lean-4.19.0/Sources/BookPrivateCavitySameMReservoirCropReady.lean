module

public import BookPrivateCavitySameMReservoirRowCrop
public import BookPrivateCavitySameMReservoirSharpInput
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Classical Filter
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V] [Fintype (Sym2 V)]

noncomputable def pinActivityCap (n : ℝ) : ℝ := (13/10:ℝ)/(Real.sqrt n)

theorem physical_pin_branching_margin (n d : ℝ) (hn : 0<n) (hd : d≤(18/25:ℝ)*Real.sqrt n) :
    d*pinActivityCap n≤(117/125:ℝ) ∧ (117/125:ℝ)<1 := by
  have hx : 0<Real.sqrt n := Real.sqrt_pos.2 hn
  constructor
  · unfold pinActivityCap
    have h := mul_le_mul_of_nonneg_right hd (show 0≤(13/10:ℝ)/Real.sqrt n by positivity)
    refine h.trans_eq ?_
    field_simp [hx.ne']
    ring
  · norm_num

theorem physical_pin_ratio_threshold (H Δ t : ℕ) (q D : ℝ) (hq : 0<q) (hD : 0<D)
    (hH : (29/100:ℝ)*q*D^4≤H)
    (hT : ((t+1:ℕ):ℝ)≤(37/100:ℝ)*q*D^3)
    (hCost : ((t*(1+3*Δ):ℕ):ℝ)≤(1/1000:ℝ)*q*D^4) :
    0<H-t*(1+3*Δ) ∧ ((t+1:ℕ):ℝ)/((H-t*(1+3*Δ):ℕ):ℝ)≤(13/10:ℝ)/D := by
  have hPos : 0<(H:ℝ)-((t*(1+3*Δ):ℕ):ℝ) := by nlinarith [show 0<q*D^4 by positivity]
  have hNat : t*(1+3*Δ)<H := by
    have h := sub_pos.mp hPos
    exact_mod_cast h
  have hC : (0:ℝ)<((H-t*(1+3*Δ):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hNat
  refine ⟨Nat.sub_pos_of_lt hNat,(div_le_iff₀ hC).mpr ?_⟩
  rw [Nat.cast_sub hNat.le]
  have hE : (289/1000:ℝ)*q*D^4≤(H:ℝ)-((t*(1+3*Δ):ℕ):ℝ) := by linarith
  have h := mul_le_mul_of_nonneg_left hE (show (0:ℝ)≤(13/10:ℝ)/D by positivity)
  have hEq : (13/10:ℝ)/D*((289/1000:ℝ)*q*D^4)=(3757/10000:ℝ)*q*D^3 := by
    field_simp [hD.ne']; ring
  rw [hEq] at h
  nlinarith [show 0≤q*D^3 by positivity]

theorem physical_crop_ready (A : V→V→Bool) (sym : ∀x y,A x y=A y x) (b : Sym2 V→Bool)
    (X Y : RowState V) (d : ℕ) (hG : PhysicalSharpInput A sym b)
    (hx₁ : X.1.card≤d) (hx₂ : X.2.card≤d) (hy₁ : Y.1.card≤d) (hy₂ : Y.2.card≤d)
    (hSmall₁ : (4:ℝ)*d≤fixedMaskQ (Fintype.card V)*Fintype.card V/40)
    (hSmall₂ : (4:ℝ)*(d:ℝ)^2≤(fixedMaskQ (Fintype.card V))^2*(Fintype.card V:ℝ)^2/320)
    (hMass : (29/100:ℝ)*fixedMaskQ (Fintype.card V)*(Fintype.card V:ℝ)^2 + 4*(d:ℝ)^2 ≤
       (1-fixedMaskEpsilon (Fintype.card V))*fixedMaskQ (Fintype.card V)*(freeFullSites A).card)
    :
    let n := (Fintype.card V:ℝ)
    let q := fixedMaskQ n
    let L := physicalReservoir A sym b
    let H := rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2
    let F := fullExposedEdges A sym b
    let C := privateEdges F
    let T := restrictConstraints (reservoirTriangles physicalTriangleSites F L) C H
    (∀ e∈H,physicalU e≠physicalV e) ∧
    Admissible (3*fixedMaskK n) H T C ∧ (∀ e∈H,Compatible T C {e}) ∧
    (∀ S : Finset V, q*n/40*((min S.card (Fintype.card V-S.card):ℕ):ℝ) ≤
      ((crossingSet H physicalU physicalV S).card:ℝ)) ∧
    (∀ S : Finset V, q^2*n^2/320≤((H\crossingSet H physicalU physicalV S).card:ℝ)) ∧
    (29/100:ℝ)*q*n^2≤H.card := by
  dsimp only
  let n := (Fintype.card V:ℝ)
  let q := fixedMaskQ n
  let L := physicalReservoir A sym b
  let H := rowReservoir L X.1 X.2∩rowReservoir L Y.1 Y.2
  have hHL : H⊆L := (Finset.inter_subset_left : H⊆rowReservoir L X.1 X.2).trans (rowReservoir_subset L X.1 X.2)
  obtain ⟨hC,hB,hS⟩ := row_intersection_crop_geometries L X Y d hx₁ hx₂ hy₁ hy₂
    (q*n/20) (q^2*n^2/160) hG.ordinary.cross hG.ordinary.noncross
  refine ⟨fun e he => hG.ordinary.endpoints e (hHL he),
    admissible_restrict hG.ordinary.adm hHL,?_,?_,?_,?_⟩
  · intro e he k hk hSub
    exact hG.ordinary.feasible e (hHL he) k (Finset.mem_filter.mp hk).1 hSub
  · intro S
    refine (mul_le_mul_of_nonneg_right (show q*n/40≤q*n/20-4*d by linarith) (by positivity)).trans (hB S)
  · intro S
    exact (show q^2*n^2/320≤q^2*n^2/160-4*(d:ℝ)^2 by linarith).trans (hS S)
  · have hT : (L.card:ℝ)≤H.card+4*(d:ℝ)^2 := by exact_mod_cast hC
    have hT' := hG.lower
    linarith

end JSP960.BookPrivateCavity.SameM.Reservoir

