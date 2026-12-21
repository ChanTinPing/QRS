module

public import SATEnergyBipartiteRepeat
public import SATEnergyActualBill
@[expose] public section

/-!
# Large true colour reservoirs and small stock in the released sampler

On the released common-scale Garden event, both colour classes have
size at least t^390, rather than an extra postulated minimum count.
Fitted decoding identifies the physical left-hole reservoir with the
open graph's actual holes, so each left-colour stock is at most t^300.
The original unconditioned tape leaves this band with vanishing mass.
-/
noncomputable section
open scoped Classical BigOperators Topology
namespace Response.SATModel.EnergyBridge
-- Fixed proof exponents in this file go up to 400.
set_option exponentiation.threshold 512
open Finset Filter Response.ER Response.SATGraph Response.SATGraph.Bipartite
open Response.SATGraph.Slate Response.SATGraph.Powers

variable {I A : Type} [Fintype I] {h : ℕ}

theorem open_hole_iff_physical_exists (l r : I → A)
    (P : Pairing flip (col l r))
    (G : OpenGraph I h) (hshow : exhibit G = Bipartite.visible l r P) (x : I) :
    P.Hole (Sum.inl x) ↔ x ∈ G.1.val := by
  constructor
  · intro hh
    by_contra hnot
    let a : Used G.1 := ⟨x,hnot⟩
    have he : (Sum.inl x,Sum.inr (G.2 a)) ∈ exhibit G := ⟨a,rfl⟩
    rw [hshow] at he
    exact hh _ he.1
  · intro hh y ha
    have he : (Sum.inl x,y) ∈ Bipartite.visible l r P := ⟨ha,rfl⟩
    rw [← hshow] at he
    obtain ⟨z,hz⟩ := he
    have hx : z.val = x := Sum.inl.inj (congrArg Prod.fst hz)
    exact z.property (by simpa only [hx] using hh)

theorem left_stock_le_open_holes (l r : I → A)
    (P : Pairing flip (col l r))
    (G : OpenGraph I h) (hshow : exhibit G = Bipartite.visible l r P) (a : A) :
    P.stock (false,a) ≤ h := by
  let e : {x : I // l x = a ∧ x ∈ G.1.val} → P.Supply (false,a) := fun x =>
    ⟨Sum.inl x.val,Prod.ext rfl x.property.1,(open_hole_iff_physical_exists l r P G hshow x.val).mpr x.property.2⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (Sum.inl.inj (congrArg Subtype.val he))
  have hs : Function.Surjective e := by
    rintro ⟨z,hc,hh⟩
    cases z with
    | inl x =>
      exact ⟨⟨x,congrArg Prod.snd hc,(open_hole_iff_physical_exists l r P G hshow x).mp hh⟩,rfl⟩
    | inr x =>
      have he := congrArg Prod.fst hc
      change true = false at he
      contradiction
  unfold Pairing.stock
  have he := Fintype.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)
  refine (card_same_fintype _ _).le.trans (he.symm.le.trans ?_)
  rw [Fintype.card_subtype]
  refine (Finset.card_le_card (t := G.1.val) (fun x hx => (mem_filter.mp hx).2.2)).trans_eq G.1.property

variable {α : ℝ} (F : PaperFactory α)

abbrev FactoryRawTape (t : ℕ) := BaseTape (Fin (t^400) → F.X) F.A (FactoryTapeLength F t)

def actualBandTape (t : ℕ) (z : FactoryRawTape F t) : Prop :=
  F.sampler.good (t^400) (FactoryTapeLength F t) ((t:ℝ)^(205:ℤ)) z

def factoryRawTapeLaw (t : ℕ) : Probe.Law (FactoryRawTape F t) :=
  sample (Probe.iid F.sampler.q (Fin (t^400))) F.sampler.p (Fin (FactoryTapeLength F t))

theorem actualBand_fit (t : ℕ) (W : Garden.Window.Natural F.sampler t)
    (z : FactoryRawTape F t) (hz : actualBandTape F t z) :
    fit (book (n := t^400) F.sampler.left) (book (n := t^400) F.sampler.right) z := by
  unfold Garden.Window.Natural at W
  let _ : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let _ : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) W.big⟩
  have hh : t^300 ≤ t^400*(F.u*3) := (Nat.le_add_right _ _).trans (W.free W.warm)
  have hg (a : F.A) : 2*((t:ℝ)^(205:ℤ)) ≤
      ((↑(t^400*(F.u*3):ℕ):ℝ) - (FactoryTapeLength F t:ℝ))*F.sampler.p.w a := by
    unfold FactoryTapeLength
    rw [Nat.cast_sub hh,sub_sub_cancel]
    exact (W.two.mul W.width.hi).le (W.holes.lo.mul (W.coin a)) (by decide)
  unfold actualBandTape Garden.good at hz
  intro a
  simpa using cap_band (j := 0) hz.1.1 hz.1.2 hz.2 (by simpa using hg) a

set_option maxRecDepth 4096 in
theorem actualBand_colour_floor (t : ℕ) (W : Garden.Window.Natural F.sampler t)
    (z : FactoryRawTape F t) (hz : actualBandTape F t z) (s : Bool × F.A) :
    t^390 ≤ Fintype.card (AllColour
      (col (book (n := t^400) F.sampler.left z.1) (book (n := t^400) F.sampler.right z.1)) s) := by
  unfold Garden.Window.Natural at W
  let _ : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let _ : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) W.big⟩
  unfold actualBandTape Garden.good at hz
  have hn : (2:ℝ) ≤ t := Fact.out
  have ht : (1:ℝ) ≤ t := by linarith
  have hband := (abs_le.mp (count_side hz.1.1 hz.1.2 s)).1
  have hmass₀ := (W.main.lo.mul (W.coin s.2)).bound
  have hmass : (t:ℝ)^399 ≤ ((↑(t^400*(F.u*3):ℕ):ℝ))*F.sampler.p.w s.2 := by
    refine le_trans (b := (↑(t^400:ℕ):ℝ)*F.sampler.p.w s.2) ?_
      (mul_le_mul_of_nonneg_right ?_ (F.sampler.p.nonneg s.2))
    · convert hmass₀ using 1; norm_num
    · exact Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (Nat.mul_pos (NeZero.pos _) (by decide)))
  have h₁ : (t:ℝ)^390 ≤ (t:ℝ)^398 := pow_le_pow_right₀ ht (by decide)
  have h₂ : (t:ℝ)^205 ≤ (t:ℝ)^398 := pow_le_pow_right₀ ht (by decide)
  have h₃ : 2*(t:ℝ)^398 ≤ (t:ℝ)^399 := by
    have hmul : 2*(t:ℝ)^398 ≤ (t:ℝ)*(t:ℝ)^398 :=
      mul_le_mul_of_nonneg_right hn (pow_nonneg (Nat.cast_nonneg t) 398)
    exact hmul.trans_eq ((mul_comm (t:ℝ) ((t:ℝ)^398)).trans (pow_succ (t:ℝ) 398).symm)
  have hreal : (t:ℝ)^390 ≤
      (pile (col (book (n := t^400) F.sampler.left z.1) (book (n := t^400) F.sampler.right z.1)) s:ℝ) := by
    have he : (t:ℝ)^(205:ℤ) = (t:ℝ)^(205:ℕ) := by norm_num
    rw [he] at hband
    linarith only [hband,hmass,h₁,h₂,h₃]
  have hC : t^390 ≤ pile
    (col (book (n := t^400) F.sampler.left z.1) (book (n := t^400) F.sampler.right z.1)) s := by
    exact_mod_cast hreal
  exact hC.trans_eq (card_same_fintype _ _)

theorem actualBand_toll (t : ℕ) (W : Garden.Window.Natural F.sampler t) :
    (0 ≤ bad (factoryRawTapeLaw F t) (actualBandTape F t)) ∧
    bad (factoryRawTapeLaw F t) (actualBandTape F t) ≤ (t:ℝ)^(-996:ℤ) := by
  unfold Garden.Window.Natural at W
  let _ : NeZero (F.u*3) := ⟨Nat.mul_ne_zero (NeZero.ne _) (by decide)⟩
  let _ : Fact (2 ≤ (t:ℝ)) := ⟨le_trans (by norm_num) W.big⟩
  have hk : 0 < FactoryTapeLength F t :=
    (W.stock_pos W.warm).trans_le (Nat.sub_le_sub_left (Nat.le_add_right (t^300) (F.u*3)) _)
  refine ⟨sub_nonneg.mpr (Response.ER.Pins.mem _ _).2, ?_⟩
  exact (F.sampler.bulk W.big_graph hk W.width.hi.nn).trans
    (W.triple hk (Nat.sub_le ..)).bound

theorem factory_actual_band_vanishes :
    Tendsto (fun t => bad (factoryRawTapeLaw F t) (actualBandTape F t)) atTop (𝓝 0) := by
  have hu := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := Garden.Window.ample F.sampler
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hh.mono (fun t W => (actualBand_toll F t W).1)) (hh.mono (fun t W => ?_))
  refine (actualBand_toll F t W).2.trans ?_
  unfold Garden.Window.Natural at W
  change (t:ℝ)^(-996:ℤ) ≤ (t:ℝ)⁻¹
  rw [← zpow_neg_one]
  exact zpow_le_zpow_right₀ (by linarith [W.big]) (by decide : (-996:ℤ) ≤ -1)

#print axioms left_stock_le_open_holes
#print axioms actualBand_fit
#print axioms actualBand_colour_floor
#print axioms actualBand_toll
#print axioms factory_actual_band_vanishes
end Response.SATModel.EnergyBridge
