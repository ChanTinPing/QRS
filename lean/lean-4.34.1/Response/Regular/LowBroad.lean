module

public import Response.Regular.LowSharp
@[expose] public section

open Real Finset Filter Topology Equiv Response.ER Response.ER.Profile
open scoped Classical
noncomputable section
namespace Response.Regular.Low
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {k n : ℕ} {p t δ : ℝ} {g : FixedInput (Fin k) n p}

def inside (V : Type) [Fintype V] [DecidableEq V] (k n : ℕ) (p t : ℝ) :=
  univ.filter fun x : StarTape V (Fin k) (n+1) =>
    ∀ a : GoodWord (Fin k) (n+1),
      starLaw p a.val ≤ exp t * ((histogram x a.val:ℝ)/Fintype.card V) ∧
      (histogram x a.val:ℝ)/Fintype.card V ≤ exp t * starLaw p a.val

theorem projected (x : V → TwoWords (Fin k) n) (h : 0 < Fintype.card V)
    (f : TwoWords (Fin k) n → GoodWord (Fin k) (n+1))
    (ok : project x f ∈ inside V k n p t) : approximate p t (sample x h) f := by
  intro i
  have hist : histogram (f ∘ x) i = histogram (project x f) i.val := by
    simp only [hist_sum,project,Function.comp_apply,Subtype.val_inj]
  rw [sample_fiber,hist]
  exact (mem_filter.mp ok).2 i

def allLow (p t : ℝ) (h : 0 < Fintype.card V) (δ : ℝ) :=
  univ.filter fun x : V → TwoWords (Fin k) n => region p (5*δ) t (sample x h)

theorem broad_cover (g : FixedInput (Fin k) n p) (t : ℝ) (h : 0 < Fintype.card V)
    (φ : E × Bool ≃ V × Fin (n+1)) (σ : Perm (E × Bool)) (u : Finset (Twin.Msg V k n))
    (ok : u ⊆ messageFamily φ (inside V k n p t) σ) :
    Twin.low (groupedNet φ σ) u δ ⊆
      ((allLow (k:=k) (n:=n) p t h δ).filter (fun x => ∀ i, (labels φ wordPorts x (σ (i,false))).swap =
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
  refine mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,projected x h _ ma,projected x h _ mb,
    reversible φ wordPorts Prod.swap_swap x h σ pair,?_⟩,pair⟩,Prod.ext ea.symm eb.symm⟩
  intro i j
  have size : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by simpa using g.many)
  have lt : 0 < (k:ℝ)-1 := by linarith
  rw [sample_fiber,Fintype.card_fin]
  apply (le_div_iff₀ lt).mpr
  have c : (k:ℝ) * ((histogram (centres ∘ x) (some i,some j):ℝ)/Fintype.card V) ≤ 5*δ :=
    cap i j
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans c

variable [DecidableEq E]

theorem broad_average (g : FixedInput (Fin k) n p) (t : ℝ) (h : 0 < Fintype.card V)
    (φ : E × Bool ≃ V × Fin (n+1)) (u : Perm (E × Bool) → Finset (Twin.Msg V k n))
    (ok : ∀ σ, u σ ⊆ messageFamily φ (inside V k n p t) σ) :
    permAvg (fun σ => ((Twin.low (groupedNet φ σ) (u σ) δ).card:ℝ)) ≤
      ∑ x ∈ allLow (k:=k) (n:=n) p t h δ, matching Prod.swap (labels φ wordPorts x) := by
  unfold permAvg matching
  conv_rhs => rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  have size := (card_le_card (broad_cover (δ:=δ) g t h φ σ _ (ok σ))).trans card_image_le
  refine (Nat.cast_le (α:=ℝ)).mpr size |>.trans_eq ?_
  simp only [← compatible_fit,indicator,Function.comp_apply,← sum_filter,
    sum_const,nsmul_eq_mul,mul_one]

end Response.Regular.Low
