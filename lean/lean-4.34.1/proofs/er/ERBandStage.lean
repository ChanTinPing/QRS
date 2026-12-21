module

public import ERBandPrefix
public import Response.ERLower.SingleCertified
@[expose] public section

/-! A buffered row built directly from the finite star experiment.
The visible label is the sequence of degrees. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k n l m h : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A)

structure Buffer (n m h : ℕ) (r : ℝ) : Prop where
  invol : Function.Involutive rev
  sym : ∀ s, supply hd π (rev s) = supply hd π s
  blocks : 0 < n
  requests : 0 < m
  radius : 0 ≤ r
  size : n*B l = m+h
  safe : exposure A l n m r < 1
  room : ∀ s, 2*r + 2*B l ≤ (2*(n*B l:ℝ)-2*m) * (marginal hd π).w s

variable {hd π rev} {r : ℝ} (b : Buffer hd π rev n m h r)

def Buffer.trial (b : Buffer hd π rev n m h r) :
    SingleStage rev (Input l A k n) (Fin n → Z l) (Slots (n*B l)) m (2*B l) (2*h) where
  hr := b.invol
  q := inventory hd π n
  requests := marginal hd π
  words := labels
  label x i := (x i).1
  event := bands hd π rev r
  positive := (bands_bad hd π rev b.invol b.sym b.blocks b.requests b.radius).trans_lt b.safe
  size := by simp [Profile.Slots,b.size]; ring
  buffer := fun _ hw => bands_buffer hd π rev hw b.room

theorem Buffer.near (b : Buffer hd π rev n m h r) [NeZero (2*h)] {ρ : ℝ}
    (scale : 2*r ≤ (2*h:ℝ)*ρ) : b.trial.NearStock (marginal hd π) ρ := by
  apply SingleStage.near_of_two_bands _ _ (δ₁:=r) (δ₂:=r)
  · intro z a
    have e := z.property.1 a
    rw [show (2*(n*B l):ℕ) = 2*m+2*h by rw [b.size]; ring] at e
    push_cast at e ⊢
    exact e
  · intro z a
    have e := z.property.2 a
    push_cast at e
    exact e
  · push_cast
    linarith

#print axioms Buffer.near
end Response.ERLower.Macro
