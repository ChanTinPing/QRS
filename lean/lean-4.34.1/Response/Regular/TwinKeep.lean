module

public import Response.Regular.ColouredLoss
public import Response.Regular.ForestLower
public import Response.Regular.IsolationLoss
public import Response.Regular.TwinSecond
@[expose] public section

open Finset Real Equiv Response.ER Response.ER.Profile Response.ER.Warning
open Response.Regular.Residual Response.Regular.Coloured
open scoped Classical
noncomputable section
namespace Response.Regular.Twin

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n j : ℕ} {p η δ ρ : ℝ} {g : FixedInput (Fin k) n p}

def keep (G : Graph V n) (δ : ℝ) (r b L : ℕ) (s t : ℝ) (m : Msg V k n)
    (h : V → Option (Fin k)) :=
  (∀ v, ¬ G.exposed m v) ∧ enough G m h b ∧
    smallBlocks G m (t^2/(2*k)) ∧ sparseAt G L s ∧ NoLargeChanges G m h k δ r

def restricted (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1)) (δ : ℝ)
    (r b L : ℕ) (s t : ℝ) (σ : Perm (E × Bool)) :=
  (messageFamily φ (typeSet V P.t) σ).filter fun m =>
    keep (groupedNet φ σ) δ r b L s t m (hard (groupedNet φ σ) m)

omit [DecidableEq V] in
theorem eligible {G : Graph V n} {m : Msg V k n} {h : V → Option (Fin k)}
    {r b L : ℕ} {s t : ℝ} (hk : 0 < k)
    (val : G.Valid m h) (e : keep G δ r b L s t m h) :
    ∃ B : V → V, G.Eligible (T:=Fin k) t B 0 b m := by
  obtain ⟨no,⟨D,siz,cold,safe⟩,⟨B,stable,mass⟩,_⟩ := e
  refine ⟨B,⟨h,D,val,siz,cold,safe⟩,?_,stable,?_⟩
  · have z : G.exceptional m = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun v hv => no v ((G.mem_exceptional _ _).mp hv)
    simp [z]
  · rw [Fintype.card_fin,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp mass

theorem satisfies (P : StarProfile V E g η) (φ : E × Bool ≃ V × Fin (n+1))
    {r b L : ℕ} {s t : ℝ} (σ : Perm (E × Bool))
    (hl : 0 < L) (hb : 0 < b) (ht : 0 < t)
    (cost : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) + 0.475*Fintype.card V/k ≤ ((b-1:ℕ):ℝ))
    (bit : s + (Fintype.card (V × Fin (n+1)) / L:ℕ) ≤ ρ*Fintype.card V)
    (rad : ((2*r:ℕ):ℝ) ≤ ρ*Fintype.card V)
    (sm : exp η-1 + ((k:ℝ)/Fintype.card V)*(2*t) ≤ min δ (1/((j:ℝ)+1))) :
    Cut P (groupedNet φ σ) (restricted P φ δ r b L s t σ) j δ ρ := by
  let G := groupedNet φ σ
  let u := restricted P φ δ r b L s t σ
  have kk := g.many
  rw [Fintype.card_fin] at kk
  have hk : 0 < k := by omega
  have a (m) (hm : m ∈ u) : G.Valid m (hard G m) ∧ keep G δ r b L s t m (hard G m) := by
    obtain ⟨v,e⟩ := mem_filter.mp hm
    obtain ⟨_,h,val⟩ := (mem_filter.mp v).2
    exact ⟨by rw [hard,← ((valid_tape G rfl m h).mp val).2.2]; exact val,e⟩
  rcases u.eq_empty_or_nonempty with z|⟨m,hm⟩
  · exact Or.inl z
  obtain ⟨bad,hs,z⟩ := (a m hm).2.2.2.2.1
  let : Nonempty (V → V) := ⟨id⟩
  choose! B f using fun y (hy : y ∈ u) => eligible hk (a _ hy).1 (a _ hy).2
  refine Or.inr ⟨bad,L,b,r,t,B,hl,hb,ht,hs,?_,?_,rad,sm,f,?_,?_⟩
  · rw [Nat.cast_add]; exact (add_le_add (add_le_add z le_rfl) le_rfl).trans cost
  · rw [Nat.cast_add]; exact (add_le_add z le_rfl).trans bit
  · exact fun _ v => (mem_filter.mp (mem_filter.mp v).1).2.1
  · exact fun y v => (a y v).2.2.2.2.2

end Response.Regular.Twin
