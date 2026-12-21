module

public import Response.ER.Mixture
public import Response.ER.Peel
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

abbrev Graph (V : Type) := Finset (V × V)
def edge (x y : V) (G : Graph V) := insert (x,y) (insert (y,x) G)
omit [Fintype V] [Nontrivial V] in
theorem edge_symm (x y : V) (G : Graph V) : edge x y G = edge y x G := insert_comm _ _ _
omit [Fintype V] [Nontrivial V] in
theorem edge_comm (x y a b : V) (G : Graph V) :
    edge x y (edge a b G) = edge a b (edge x y G) := by ext; simp only [edge,mem_insert]; tauto

omit [DecidableEq V] in
theorem size : 1 < (Fintype.card V:ℝ) := by
  exact_mod_cast Fintype.one_lt_card

def off (x : V) : Probe.Law V where
  w y := if y = x then 0 else ((Fintype.card V:ℝ)-1)⁻¹
  nonneg y := by have h := size (V := V); split <;> positivity
  total := by
    let d := (Fintype.card V:ℝ) - 1
    have hd : 0 < d := sub_pos.mpr size
    have he (y : V) : (if y = x then (0:ℝ) else d⁻¹) =
        d⁻¹ - (if y = x then d⁻¹ else 0) := by split <;> simp
    change ∑ y, (if y = x then (0:ℝ) else d⁻¹) = 1
    simp only [he,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
    rw [← sub_one_mul]; exact mul_inv_cancel₀ hd.ne'

def star (x : V) : Step (Graph V) where
  L := {
    toFun := fun f G => avg (off x) (fun y => f (edge x y G))
    map_add' := by intro f g; ext G; exact add _ _ _
    map_smul' := by intro c f; ext G; exact scale _ _ _ }
  mono := fun _ _ h _ => Probe.mono _ (fun _ => h _)
  total := by ext G; exact avg_const (off x) 1

def draw (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] : Step (Graph V) where
  L := {
    toFun := fun f G => avg (uniform V) (fun x => (star x).L f G)
    map_add' := by intro f g; ext G; simp only [map_add,Pi.add_apply,add]
    map_smul' := by intro c f; ext G; simp only [map_smul,Pi.smul_apply,smul_eq_mul,scale,RingHom.id_apply] }
  mono := fun _ _ h G => Probe.mono _ (fun x => (star x).mono h G)
  total := by
    ext G
    change avg (uniform V) (fun x => (star x).L 1 G) = _
    simp only [Step.total,Pi.one_apply,avg_const]

theorem star_comm (x y : V) : Commute ((star x).L : Op _) (star y).L := by
  apply LinearMap.ext
  intro f
  funext G
  change avg (off x) (fun a => avg (off y) (fun b => f (edge y b (edge x a G)))) = _
  rw [swap]
  simp_rw [edge_comm y _ x]
  rfl

theorem draw_comm (v : V) : Commute ((star v).L : Op _) (draw V).L := by
  apply LinearMap.ext
  intro f
  funext G
  change avg (off v) (fun a => avg (uniform V) (fun x => (star x).L f (edge v a G))) =
    avg (uniform V) (fun x => (star x).L ((star v).L f) G)
  rw [swap]
  apply congrArg (avg _)
  funext x
  exact congrArg (fun L : Op (Graph V) => L f G) (star_comm v x).eq

def chance (V : Type) [Fintype V] := (2:ℝ) / Fintype.card V
def rest (v : V) : Op (Graph V) := (draw V).L - chance V • (star v).L

theorem off_symm (x y : V) : (off x).w y = (off y).w x := by simp [off,eq_comm]

theorem dominates (v : V) (f : Graph V → ℝ) (G : Graph V)
    (hf : ∀ x y, x ≠ v → y ≠ v → 0 ≤ f (edge x y G)) :
    chance V * (star v).L f G ≤ (draw V).L f G := by
  let a (x y : V) := (off x).w y * f (edge x y G)
  have h (x : V) : (if x = v then (star v).L f G else 0) + a v x ≤ (star x).L f G := by
    split
    · subst x; simp [a,off]
    · rename_i hx
      rw [zero_add,show a v x = a x v by unfold a; rw [off_symm,edge_symm]]
      change a x v ≤ ∑ y, a x y
      rw [← add_sum_erase _ _ (mem_univ v)]
      exact le_add_of_nonneg_right (sum_nonneg fun y hy =>
        mul_nonneg ((off x).nonneg _) (hf x y hx (mem_erase.mp hy).1))
  have hh := sum_le_sum (s := univ) (fun x _ => h x)
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ v)] at hh
  change (star v).L f G + (star v).L f G ≤ _ at hh
  change 2 / (Fintype.card V:ℝ) * _ ≤ ∑ x, (Fintype.card V:ℝ)⁻¹ * (star x).L f G
  rw [← mul_sum,div_eq_mul_inv,mul_comm (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rwa [two_mul]) (by positivity)

theorem rest_mono (v : V) : Monotone (rest v) := by
  intro f g h G
  have hh := dominates v (g-f) G (fun _ _ _ _ => sub_nonneg.mpr (h _))
  simp only [rest,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at hh ⊢
  linarith

def clear (v : V) : Set (Graph V) := {G | ∀ e ∈ G, e.1 ≠ v ∧ e.2 ≠ v}

theorem stay (v : V) {f g : Graph V → ℝ} (h : ∀ G ∈ clear v, f G ≤ g G) :
    ∀ G ∈ clear v, rest v f G ≤ rest v g G := by
  intro G hG
  have hh := dominates v (g-f) G (by
    intro x y hx hy
    apply sub_nonneg.mpr
    apply h
    intro e he
    simp only [edge,mem_insert] at he
    rcases he with rfl|rfl|he
    · exact ⟨hx,hy⟩
    · exact ⟨hy,hx⟩
    exact hG e he)
  simp only [rest,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul] at hh ⊢
  linarith

def skip (v : V) : Step (Graph V) where
  L := rest v + chance V • (1 : Op (Graph V))
  mono := fun _ _ h G => add_le_add (rest_mono v h G)
    (mul_le_mul_of_nonneg_left (h G) (show 0 ≤ chance V by unfold chance; positivity))
  total := by simp [rest,Step.total]

theorem decomposition (v : V) : Split (skip v) (draw V) (star v).L (rest v) (chance V) where
  pos := by unfold chance; positivity
  mono := rest_mono v
  base := rfl
  full := by simp [rest]
  commute := (draw_comm v).sub_right ((Commute.refl _).smul_right _)
end Response.ER.Delay
