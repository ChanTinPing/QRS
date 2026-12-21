module

public import Response.SAT.GCharges
public import Response.SAT.GHorner
public import Response.SAT.GMini
public import Response.SAT.GDiagonalCode
@[expose] public section

noncomputable section
namespace Response.SAT.Frame.GridMenu

open MeasureTheory Real
open SATModel.Field.Mesh (pair pair_mass atoms position law_eval pair_eval purse Slot)
open SATModel.Pack (Batch)
open Horner (rootNode root_pos root_le_one)
variable {c e : ℝ}

def denom (i j a b : ℕ) (c e : ℝ) : ℝ :=
  c*rootNode i/(rootNode j*rootNode b) +
  e*rootNode j/(rootNode i*rootNode a) - c*e*rootNode i*rootNode j

theorem node_sq_mem (i : ℕ) : rootNode i ^ 2 ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨pow_pos (root_pos _) _,pow_le_one₀ (root_pos _).le (root_le_one _)⟩

theorem single_atom (hc : c ∈ Set.Ioc (0:ℝ) 1) (he : e ∈ Set.Ioc (0:ℝ) 1)
    (i j a b : ℕ) :
    atomZ (c*rootNode i^2) (e*rootNode j^2) (rootNode a) (rootNode b)/√(c*e) =
      1/denom i j a b c e := by
  have pi := root_pos i
  have pj := root_pos j
  have pa := root_pos a
  have pb := root_pos b
  have hp : 0 < √(c*e) := Real.sqrt_pos.2 (mul_pos hc.1 he.1)
  have h₁ : c*rootNode i^2 ∈ Set.Ioc (0:ℝ) 1 := prod_pos hc (node_sq_mem i)
  have h₂ : e*rootNode j^2 ∈ Set.Ioc (0:ℝ) 1 := prod_pos he (node_sq_mem j)
  have hd := mass_pos (prod_pos h₁ ⟨pa,root_le_one _⟩) (prod_pos h₂ ⟨pb,root_le_one _⟩)
  have hs : √((c*rootNode i^2)*(e*rootNode j^2)) =
      √(c*e)*(rootNode i*rootNode j) := by
    rw [show (c*rootNode i^2)*(e*rootNode j^2) =
      (c*e)*(rootNode i*rootNode j)^2 by ring,
      Real.sqrt_mul (mul_nonneg hc.1.le he.1.le),
      Real.sqrt_sq (mul_nonneg pi.le pj.le)]
  have hw : denom i j a b c e =
      massZ (c*rootNode i^2*rootNode a) (e*rootNode j^2*rootNode b) /
        (rootNode i*rootNode j*rootNode a*rootNode b) := by
    unfold denom massZ
    field_simp [pi.ne',pj.ne',pa.ne',pb.ne']
  rw [atomZ, hs, hw]
  have hd' : c*rootNode i^2*rootNode a+e*rootNode j^2*rootNode b -
      (c*rootNode i^2)*(e*rootNode j^2)*rootNode a*rootNode b =
      massZ (c*rootNode i^2*rootNode a) (e*rootNode j^2*rootNode b) := by unfold massZ; ring
  rw [hd']
  field_simp [hd.ne',hp.ne',pi.ne',pj.ne',pa.ne',pb.ne']


def spot (i j : ℕ) (c e : ℝ) (a b : ℕ) : ℝ :=
  (31/32:ℝ)^(i+j+a+b) /
    (c*(31/32:ℝ)^(2*i+a)+e*(31/32:ℝ)^(2*j+b)-
      c*(31/32:ℝ)^(2*i+a)*(e*(31/32:ℝ)^(2*j+b)))

theorem spot_eq (i j a b : ℕ) (c e : ℝ) : 1/denom i j a b c e = spot i j c e a b := by
  have pi := root_pos i
  have pj := root_pos j
  have pa := root_pos a
  have pb := root_pos b
  let x := rootNode i
  let y := rootNode j
  let u := rootNode a
  let v := rootNode b
  have hx : x ≠ 0 := pi.ne'
  have hy : y ≠ 0 := pj.ne'
  have hu : u ≠ 0 := pa.ne'
  have hv : v ≠ 0 := pb.ne'
  have xx : ((31/32:ℝ)^2)^i = x^2 := by
    unfold x rootNode
    rw [←pow_mul,Nat.mul_comm 2 i,pow_mul]
  have yy : ((31/32:ℝ)^2)^j = y^2 := by
    unfold y rootNode
    rw [←pow_mul,Nat.mul_comm 2 j,pow_mul]
  simp only [spot,pow_add,pow_mul,xx,yy]
  rw [← mul_assoc c, ← mul_assoc e]
  change 1/(c*x/(y*v)+e*y/(x*u)-c*e*x*y) =
    x*y*u*v/(c*x^2*u+e*y^2*v-c*x^2*u*(e*y^2*v))
  have hd : c*x/(y*v)+e*y/(x*u)-c*e*x*y =
      (c*x^2*u+e*y^2*v-c*x^2*u*(e*y^2*v))/(x*y*u*v) := by
    field_simp
  rw [hd,div_div_eq_mul_div,one_mul]

theorem pair_sum (L M : List Slot) (f : ℕ → ℕ → ℝ) :
    (SATModel.Field.Mesh.pack L).total (fun x => (SATModel.Field.Mesh.pack M).total
      (fun y => f x.1 y.1)) =
      (L.map fun x => (M.map fun y => (x.2:ℝ)*y.2*f x.1 y.1).sum).sum := by
  have hs (a b : ℕ) : (a:ℝ) * (SATModel.Field.Mesh.pack M).total (fun y => f b y.1) =
      (M.map fun y => (a:ℝ)*y.2*f b y.1).sum := by
    induction M with
    | nil => simp [SATModel.Field.Mesh.pack,Batch.rows,Batch.sumReal]
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      change (a:ℝ)*(x.2*f b x.1 + (SATModel.Field.Mesh.pack xs).total (fun y => f b y.1)) = _
      rw [mul_add,ih,← mul_assoc]
  induction L with
  | nil => simp [SATModel.Field.Mesh.pack,Batch.rows,Batch.sumReal]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    change (x.2:ℝ)*(SATModel.Field.Mesh.pack M).total (fun y => f x.1 y.1) +
      (SATModel.Field.Mesh.pack xs).total (fun x => (SATModel.Field.Mesh.pack M).total
        (fun y => f x.1 y.1)) = _
    rw [hs,ih]

theorem panel_eq (i j : ℕ) (hc : c ∈ Set.Ioc (0:ℝ) 1) (he : e ∈ Set.Ioc (0:ℝ) 1) :
    panelZ mini ((31/32:ℝ)^(2*i)) ((31/32:ℝ)^(2*j)) c e =
      (miniTable.map fun x => (miniTable.map fun y =>
        (x.2:ℝ)*y.2*spot i j c e x.1 y.1).sum).sum /10^16 := by
  rw [Nat.mul_comm 2 i,Nat.mul_comm 2 j,pow_mul,pow_mul]
  change panelZ mini (rootNode i^2) (rootNode j^2) c e = _
  unfold panelZ Z
  rw [mini, pair_eval miniTable mini_pos
    (Z_int (prod_pos hc (node_sq_mem i)) (prod_pos he (node_sq_mem j)) mini_alive mini_alive)]
  rw [pair_mass,mini_mass,Nat.cast_mul,div_div]
  have hm : ((10^8:ℕ):ℝ)*((10^8:ℕ):ℝ)*√(c*e) =
      √(c*e)*(10:ℝ)^16 := by push_cast; ring
  rw [hm, ← div_div, div_eq_mul_inv _ (√(c*e)), ← (pair miniTable).scale]
  apply congrArg (fun z : ℝ => z / (10 : ℝ)^16)
  have ha : (fun p : Slot × Slot => atomZ (c*rootNode i^2) (e*rootNode j^2)
      (atoms p).1.val (atoms p).2.val * (√(c*e))⁻¹) =
      fun p => spot i j c e p.1.1 p.2.1 := by
    funext p
    rw [←div_eq_mul_inv, ←spot_eq]
    exact single_atom hc he i j p.1.1 p.2.1
  rw [ha]
  exact pair_sum _ _ _

end Response.SAT.Frame.GridMenu
namespace Response.SAT.Frame.Diag

def bundle (r D : ℝ) (L : List Entry) : ℝ :=
  (L.map fun t => (t.2.2:ℝ) * panelZ mini r D ((t.1:ℝ)/7300) ((t.2.1:ℝ)/7300)).sum

theorem price_false (r D : ℝ) : priceZ mini false r D = bundle r D baseP / 2500000000 := by
  unfold priceZ mixZ blend bundle baseP
  norm_num
  ring

theorem price_true (r D : ℝ) :
    priceZ mini true r D = (bundle r D onP - bundle r D onN) / 315292500000000000 := by
  unfold priceZ mixZ blend bundle onP onN β squareScale
  norm_num
  ring

end Response.SAT.Frame.Diag
#print axioms Response.SAT.Frame.Diag.price_false
#print axioms Response.SAT.Frame.Diag.price_true
#print axioms Response.SAT.Frame.GridMenu.panel_eq
