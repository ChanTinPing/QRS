module

public import ERPortReach
public import ERStarTransfer
@[expose] public section

/-! The port-exploration bound applied to the actual residual edges
of a marked word, with all orderings read in the public coordinates. -/
noncomputable section
namespace Response.ERLower.PortPool
open Finset Equiv Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {V A : Type} [DecidableEq V] {m k : ℕ}

def display (g out : Slots m → Option (Fin k)) (e : Shuffle m) : MarkedSample m k :=
  (e,g ∘ e,out ∘ e)

variable (w : PairWord V m) (g out : Slots m → Option (Fin k))

def others (x : Slots m) := univ.filter (fun y => w y = w x ∧ y ≠ x)

def listsMeet (x y : Slots m) :=
  let L := missingList w g
  2 ≤ (L (w x)).card ∧ 2 ≤ (L (w y)).card ∧ ∃ c ∈ L (w x), c ∈ L (w y)

theorem missing_display (e : Shuffle m) :
    missingList (w ∘ e) (g ∘ e) = missingList w g := by
  funext x
  ext c
  simp only [missingList,mem_filter,mem_univ,true_and,Function.comp_apply]
  constructor
  · intro h u
    simpa only [apply_symm_apply] using h (e.symm u)
  · exact fun h u => h (e u)

theorem residual_meet (e : Shuffle m) (v : Slots m)
    (hr : residualPorts (w ∘ e) (missingList (w ∘ e) (g ∘ e)) v.1) :
    listsMeet w g (e v) (e (opposite v)) := by
  rw [missing_display] at hr
  obtain ⟨i,b⟩ := v
  obtain ⟨a,b',c,hc,hc'⟩ := hr
  cases b
  · exact ⟨a,b',c,hc,hc'⟩
  · exact ⟨b',a,c,hc',hc⟩

theorem reach_of_live (h r : ℕ) (e : Shuffle m) (v : Slots m)
    (ho : v.1.val < m-h)
    (hr : residualPorts (w ∘ e) (missingList (w ∘ e) (g ∘ e)) v.1)
    (hw : follows (w ∘ e) (g ∘ e) h r (opposite v)) :
    reach (others w) (listsMeet w g) h e r (e v) := by
  induction r generalizing v with
  | zero => trivial
  | succ r ih =>
    obtain ⟨u,eq,ne,a,b,c⟩ := hw
    rw [reach,partner,symm_apply_apply]
    exact ⟨by simpa only [old,symm_apply_apply] using ho,residual_meet w g e v hr,e u,
      mem_filter.mpr ⟨mem_univ _,eq,e.injective.ne ne⟩,ih u a b c⟩

theorem alive_le_reach (h r : ℕ) (e : Shuffle m) :
    aliveCount h r w (display g out e) ≤
      (univ.filter (reach (others w) (listsMeet w g) h e r)).card := by
  apply card_le_card_of_injOn (fun i => e (i,false))
  · intro i hi
    obtain ⟨_,ho,hr,hw⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,reach_of_live w g h r e (i,false) ho hr hw⟩
  exact (show Function.Injective (fun i => e (i,false)) from
    fun _ _ he => congrArg Prod.fst (e.injective he)).injOn

def independent (tag : Slots m → A) (rev : A → A) (r : ℕ) :=
  (∑ x, power tag rev (others w) (listsMeet w g) 0 r x) / (m:ℝ)

def overhead (a D r m h : ℕ) : ℝ := a * bill D r h * growth D r / m

theorem avg_rate [Fintype A] (q : Probe.Law (Shuffle m)) (tag : Slots m → A) (rev : A → A)
    {D : ℕ} (h r : ℕ)
    (hr : Function.Involutive rev)
    (deg : ∀ x, (others w x).card ≤ D)
    (sym : Symmetric q tag) (matched : Matched q tag rev h) :
    avg q (fun e => (aliveCount h r w (display g out e):ℝ) / m) ≤
      independent w g tag rev r + overhead (Fintype.card A) D r m h := by
  have cap := capacity_of_sym (others w) (fun x y => by
    simp only [others,mem_filter,mem_univ,true_and]
    exact and_congr eq_comm ne_comm) deg
  have b := reach_sum q tag rev (others w) (listsMeet w g) h cap
    (by simp [others]) sym matched hr r
  refine (Probe.mono q (g:=fun e =>
      ((univ.filter (reach (others w) (listsMeet w g) h e r)).card:ℝ)/m)
    (fun e => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (alive_le_reach w g out h r e)) (Nat.cast_nonneg _))).trans ?_
  unfold independent overhead
  rw [← add_div]
  unfold avg
  simp only [← mul_div_assoc,← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  exact b

#print axioms avg_rate
end Response.ERLower.PortPool
