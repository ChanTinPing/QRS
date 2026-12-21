module

public import CriticalQueryTrueResidualForestOccurrenceBridge
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Actual host forest messages satisfy both norms, from a *signed* spectral
input on the physical hole and explicit constants. No surrogate adjacency
kernel enters the statement. -/
theorem forest_physical_messages_bounds (H : Finset X) (A : X→X→ℝ) (D : ℝ) (b k : ℕ)
    (δ η U T Dtilt M : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ)) (hδ : 0≤δ)
    (hη : 0≤η) (hU : 0≤U) (hM : 0≤M)
    (hA0 : ∀ x ∈ H,∀ y ∈ H,0≤A x y) (hA1 : ∀ x ∈ H,∀ y ∈ H,A x y≤1)
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hmin : ∀ x ∈ H,D/2≤forestHostDegree H A x) :
    let w := forestHostStationary H A
    let P := forestHostTransition H A
    let phi := forestHostField H A D
    let Q := fun x y=>P x y-w y
    let E := 2*η+2*(Real.exp T*T^2)+4*(T+Real.exp T*T^2)^2
    (∀ f : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q f x)^2) ≤
      δ*(∑ x ∈ H,w x*(f x)^2)) →
    (∀ t,t.maxWidth≤b → ∀ x ∈ H,|phi t x-1|≤η) →
    (∀ t,t.maxWidth≤b → forestL2 H w (fun x=>phi t x-1)≤Dtilt) →
    η+(b:ℝ)*U≤T →
    T+Real.exp T*T^2≤1/2 →
    ((∑ j ∈ range (k+1),(2:ℝ)^j*((b:ℝ)^j*E)) +
       Real.sqrt (4*(H.card:ℝ)/D-1) * Real.sqrt (δ^k * ((b:ℝ)^(k+1)*U)^2) ≤ U) →
    (2*Real.sqrt δ*((1+Real.exp T*T)*(Dtilt+(b:ℝ)*M)) ≤ M) →
    ∀ t, t.maxWidth≤b →
      (∀ x ∈ H, |forestBranchMessage H w P phi t x|≤U) ∧
        forestL2 H w (forestBranchMessage H w P phi t)≤M := by
  dsimp only
  intro hL2 heta hDt hT hsmall hbudget hbudget2
  let w := forestHostStationary H A
  let P := forestHostTransition H A
  let phi := forestHostField H A D
  let Q := fun x y=>P x y-w y
  let m := fun v : ForestOccurrence b=>forestBranchMessage H w P phi v.1.val
  let d := fun (v : ForestOccurrence b) x=>phi v.1.val x-1
  let height := fun v : ForestOccurrence b=>v.1.val.mass
  let C := forestOccurrenceChildren b
  have hd : ∀ x ∈ H,0<forestHostDegree H A x := fun x hx=>(half_pos hD).trans_le (hmin x hx)
  have hZ : 0<∑ x ∈ H,forestHostDegree H A x := by rw [hav]; positivity
  have hw : ∀ x ∈ H,0<w x := fun x hx=>div_pos (hd x hx) hZ
  have hw1 := forest_host_stationary_sum H A hZ.ne'
  have hp : ∀ x ∈ H,∑ y ∈ H,P x y=1 := fun x hx=>forest_host_transition_sum H A x (hd x hx).ne'
  have hrow : ∀ x ∈ H, forestRowAbs H Q x≤2 := by
    intro x hx
    unfold forestRowAbs Q
    calc
      _ ≤ ∑ y ∈ H,(P x y+w y) := by
        apply sum_le_sum
        intro y hy
        have he := abs_sub_le (P x y) (0:ℝ) (w y)
        have hpos : 0≤P x y := div_nonneg (hA0 x hx y hy) (hd x hx).le
        simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg hpos,abs_of_pos (hw y hy)] using he
      _ = _ := by rw [sum_add_distrib,hp x hx,show ∑ y ∈ H,w y = 1 from hw1]; norm_num
  have hm : ∀ v x,x ∈ H →
      m v x=forestMessage H w P (fun y=>(1+d v y)*∏ j ∈ C v,(1+m j y)) x :=
    fun v x hx=>forest_occurrence_recursion H w P phi b v x
  have hSup := forest_stationary_branch_bootstrap H w P C m d height b k 2 δ
    (4*(H.card:ℝ)/D-1) η U T (by norm_num) hδ hη hU hw hw1 hp
    (forestOccurrence_children_height b) (forestOccurrence_children_card b)
    (fun v=>heta v.1.val v.1.property) hm hT hsmall hrow
    (forest_host_centered_leverage H A D hD hN hav hA0 hA1 hmin) hL2 (by
      simpa only [show (2:ℝ)*2=4 by norm_num,mul_assoc] using hbudget)
  have hL : ∀ f : X→ℝ,forestL2 H w (forestKernelApply H Q f)≤Real.sqrt δ*forestL2 H w f := by
    intro f
    unfold forestL2 forestExpect
    rw [←Real.sqrt_mul hδ]
    exact Real.sqrt_le_sqrt (hL2 f)
  have h2 := forest_stationary_branch_l2 H w P C m d height b (Real.sqrt δ) Dtilt U T M
    (Real.sqrt_nonneg _) hU hM (fun y hy=>(hw y hy).le) hw1 hp
    (forestOccurrence_children_height b) (forestOccurrence_children_card b)
    (fun v=>hDt v.1.val v.1.property)
    (fun v x hx=>(add_le_add_right (heta v.1.val v.1.property x hx) _).trans hT)
    hSup hm hsmall hL hbudget2
  intro t ht
  exact ⟨hSup (⟨t,ht⟩,0),h2 (⟨t,ht⟩,0)⟩

end
end JSP960.CriticalQuery.FixedSample
