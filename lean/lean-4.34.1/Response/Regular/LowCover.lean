module

public import Response.Regular.LowProjection
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n : ℕ} {p t δ : ℝ} {g : FixedInput (Fin k) n p}

def pool (P : StarProfile V E g t) (h : 0 < Fintype.card V) (δ : ℝ) :=
  univ.filter fun x : V → TwoWords (Fin k) n =>
    project x Prod.fst ∈ typeSet V P.t ∧ project x Prod.snd ∈ typeSet V P.t ∧
    (∀ a, (inducedLaw wordPorts (sample x h)).w a.swap = (inducedLaw wordPorts (sample x h)).w a) ∧
    (∀ i j : Fin k, fiber centres (sample x h).w (some i,some j) ≤ 5*δ/((k:ℝ)-1))

def decode (x : V → TwoWords (Fin k) n) :=
  (outTape (project x Prod.fst),outTape (project x Prod.snd))

theorem cover (P : StarProfile V E g t) (h : 0 < Fintype.card V)
    (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (u : Finset (Twin.Msg V k n))
    (ok : u ⊆ messageFamily φ (typeSet V P.t) σ) :
    Twin.low (groupedNet φ σ) u δ ⊆
      ((pool P h δ).filter (fun x => ∀ i, (labels φ wordPorts x (σ (i,false))).swap =
        labels φ wordPorts x (σ (i,true)))).image decode := by
  rintro ⟨m,l⟩ inlow
  obtain ⟨both,cap⟩ := mem_filter.mp inlow
  obtain ⟨left,right⟩ := mem_product.mp both
  obtain ⟨ma,a,va⟩ := (mem_filter.mp (ok left)).2
  obtain ⟨mb,b,vb⟩ := (mem_filter.mp (ok right)).2
  obtain ⟨ta,ea,_⟩ := (valid_tape _ rfl m a).mp va
  obtain ⟨tb,eb,_⟩ := (valid_tape _ rfl l b).mp vb
  let G := groupedNet φ σ
  let x : V → TwoWords (Fin k) n := fun i =>
    (⟨inTape G m i,ta i⟩,⟨inTape G l i,tb i⟩)
  have f : pairedTape φ σ (inTape G m) := congrArg (inTape G) ea.symm
  have j : pairedTape φ σ (inTape G l) := congrArg (inTape G) eb.symm
  have pair := aligned φ σ x f j
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ma,mb,
    reversible φ wordPorts Prod.swap_swap x h σ pair,?_⟩,pair⟩,Prod.ext ea.symm eb.symm⟩
  intro i j
  have size : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by simpa using g.many)
  have lt : 0 < (k:ℝ)-1 := by linarith
  rw [sample_fiber]
  apply (le_div_iff₀ lt).mpr
  have c : (k:ℝ) * ((histogram (centres ∘ x) (some i,some j):ℝ)/Fintype.card V) ≤ 5*δ :=
    cap i j
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans c

end Response.Regular.Low
