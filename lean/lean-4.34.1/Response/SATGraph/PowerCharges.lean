module

public import Response.SATGraph.PowerReady
@[expose] public section

/-! The pin error and the marked-channel error are smaller than
the common scale by explicit powers. -/

open scoped Classical Topology
open Finset Filter Real Response.ER Response.ER.Probe
noncomputable section
namespace Response.SATGraph
open Powers
namespace Slate.Garden
open Bipartite

variable {A D X : Type} [Fintype A] [Fintype X] [Fintype D]
    {z N h T b n t : ℕ} [NeZero b] {M : Garden A X D b}
    {R d ε ρ θ q K : ℝ} [large : Fact (2 ≤ R)]
namespace Window
variable (W : Window M R N z h T d ε ρ θ q K)
include W

section
omit [NeZero b]

theorem price_weight : Hi R (4*ε^3) (-95) :=
  W.four.mul (W.tol.hi.pow 3)

theorem price_floor : Lo R (4*ε^3) (-96) := by
  have hh := (W.tol.lo.mul W.tol.lo).mul W.tol.lo
  refine hh.relax ?_
  rw [← sq,← pow_succ]
  exact le_mul_of_one_le_left (pow_nonneg W.tol.hi.nn _) (by norm_num)

theorem symbol : Hi R (Fintype.card (Bool × A)) 2 := by
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  exact W.two.mul W.alphabet

theorem addr : Hi R (Fintype.card (Addr (Fin N) A b)) 404 := by
  simp only [Addr,At,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_ofNat]
  exact W.main.hi.mul ((W.length.mul W.two).mul (W.two.mul W.alphabet))

theorem margin_hi {k j : ℕ} (hk : Hi R k 2) (hj : Hi R j 4) :
    Hi R (margin (h+b) k T ε
      ((Fintype.card (Addr (Fin N) A b):ℝ)/↑(h+b:ℕ)) R ρ j) 150 := by
  have hu := (W.price_weight.mul W.pins.hi).mul
    ((hk.mul W.slack.hi).add (W.two.mul ((hk.pow 2).div W.oldLo)))
  have hv := hj.mul ((W.addr.div W.oldLo).add
    ((W.three.mul W.pins.hi).mul (W.tol.hi.pow 4)))
  exact (base_hi R).mul (hu.add hv)

theorem quote_hi : Hi R (quoteFee A (Fin N) (h+b) b T ε R ρ) 153 := by
  have hk : Hi R (↑((b+b-1)+1+(b+b-1):ℕ):ℝ) 4 := by
    rw [Nat.cast_add,Nat.cast_add (b+b-1),Nat.cast_one]
    exact (W.short2.add (uni R)).add W.short2
  exact (W.symbol.mul (W.margin_hi W.short2 hk)).add
    (W.three.mul (W.margin_hi W.short2 (W.short2.raise (by decide))))

theorem fine_hi : Hi R (fine A N b h T ε K ε R ρ θ) 158 := by
  have h₁ := W.simple.mul (W.margin_hi W.width2 (W.width2.raise (by decide)))
  have h₂ := (W.price_weight.mul W.pins.hi).mul W.tol.hi
  have h₃ := (W.modest.mul ((base_hi R).mul (W.width2.mul W.shift.hi))).add W.tol.hi
  exact (W.two.mul (h₁.add h₂)).add (W.price_weight.mul ((W.two.mul W.pins.hi).mul h₃))

end
theorem reserve_hi : Hi R (reserve A z N b h d q ε ε) (-27) := by
  have hr := ((W.stock le_rfl).relax (le_add_of_nonneg_right zero_le_one)).mul W.floor.lo
  have hq := W.short2.mul ((uni R).div (hr.root (b:=174) (by decide)))
  have hh := W.two.mul W.short_pay
  exact (W.tol.hi.add (W.two.mul (W.short2.mul W.tol.hi))).add ((hh.add hq).add hh)

theorem ceiling_hi : Hi R (ceiling A z N b h T d q ε ε ε R ρ θ) 163 := by
  have c₅ : Hi R 5 1 := W.small (by norm_num) (by norm_num)
  have c₆ : Hi R 6 1 := W.small (by norm_num) (by norm_num)
  have h₁ := ((c₅.mul W.price_weight).mul W.pins.hi).mul
    ((W.pins.hi.mul (W.two.div W.main.lo)).add W.reserve_hi)
  have h₂ := ((W.price_weight.mul W.pins.hi).mul
    ((c₆.mul W.length).div W.oldLo)).add W.quote_hi
  have hp := (uni R).add ((base_hi R).add (W.short2.mul (W.three.mul (base_hi R))))
  unfold ceiling
  rw [Fintype.card_fin]
  exact ((W.three.mul hp).mul (h₁.add h₂)).add (W.price_weight.mul
    (W.pins.hi.mul (((W.two.mul hp).mul hp).mul (W.alphabet.mul W.shift.hi))))

end Window
end Slate.Garden
end Response.SATGraph
