module

public import ERPriceProduct
@[expose] public section

/-! A packet made from independent subpackets has exactly the sum
of their read costs. Its port ordering can be arbitrary. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

variable {A I U V : Type} [Fintype U] [Fintype V] {n a h : ℕ}
    (b : Packet A U a) (B : Packet A V h) (e : Fin n × Fin a ≃ Fin h)
    (cut : V → Fin n → U)
    (prod : push B.law cut = iid b.law (Fin n))
    (ports : ∀ v i j, B.request v (e (i,j)) = b.request (cut v i) j)

def rearrange (e : Fin n × Fin a ≃ Fin h) :
    (Fin h → I) ≃ (Fin n → Fin a → I) :=
  (Equiv.arrowCongr e.symm (Equiv.refl I)).trans (Equiv.curry _ _ _)

include prod ports in
theorem blocks_density (p : A → ℝ) (P : I → A → ℝ) (v : Fin h → I) :
    B.density p P v = ∏ i, b.density p P (rearrange e v i) := by
  let f := fun i u => monoTest p P (b.request u) (rearrange e v i)
  have he := avg_prod_iid b.law f
  rw [← prod,avg_push] at he
  refine Eq.trans ?_ he
  unfold Packet.density
  apply congrArg (avg B.law)
  funext u
  unfold f monoTest normalizer
  rw [← Equiv.prod_comp e (fun x => p (B.request u x)),
    ← Equiv.prod_comp e (fun x => P (v x) (B.request u x)),
    Fintype.prod_prod_type,Fintype.prod_prod_type,Finset.prod_mul_distrib,
    prod_inv_distrib]
  simp only [ports]
  rfl

variable [Fintype A] [Fintype I] [Nonempty I] {p : Probe.Law A}
    (C : Centered (uniform I) p)

include prod ports in
theorem blocks_cost (pos : ∀ a, 0 < p.w a) :
    B.readCost p.w (fun i => (C.row i).w) =
      n * b.readCost p.w (fun i => (C.row i).w) := by
  let E := rearrange (I:=I) e
  have he := cash_power (uniform (Fin a → I)) _ (density_one b C pos) n
  rw [← uniform_iid] at he
  refine Eq.trans ?_ he
  unfold Packet.readCost avg
  apply Fintype.sum_equiv E
  intro v
  simp only [uniform,Fintype.card_congr E,blocks_density b B e cut prod ports]
  rfl

#print axioms blocks_cost
end Response.ERLower.ReportFixed
