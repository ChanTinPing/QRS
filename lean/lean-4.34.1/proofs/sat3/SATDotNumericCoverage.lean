module

public import SATDotNumericTable
public import SATDotMomentGridFinite
@[expose] public section

/-! A checked finite certificate covers the entire physical old/posterior
square; no continuity check is needed at strip slope jumps. -/
noncomputable section
namespace Response.SATSign.DotMoment.NumericAxis
open MeasureTheory Finset
open Response.SAT
open Response.ER (UnitInterval)

def readAt {A : Type} [Inhabited A] (xs : List A) (i : ℕ) : A := xs[i]?.getD default

def physicalCross (P : List Atom) (u : Input) : ℝ :=
  ∑ j : Fin P.length, oldPart P[j] u.1.val * postPart P[j] u.2.val

def physicalPoly (P : List (ℕ×ℤ)) (x : UnitInterval) : ℝ :=
  ∑ j : Fin P.length, ((P[j].2:ℝ)/10^12)*x.val^P[j].1

theorem dot_read {n : ℕ} {X Y : List Axis} (hx : X.length=n) (hy : Y.length=n)
    (f g : Axis→ℕ) :
    listDot f g X Y = ∑ i : Fin n, (f (readAt X i):ℤ)*(g (readAt Y i):ℤ) := by
  unfold listDot
  have H := natural_list_dot_as_finite (a:=X.map f) (b:=Y.map g)
    (by simpa using hx) (by simpa using hy)
  rw [List.zipWith_map_left,List.zipWith_map_right] at H
  have H' : (List.zipWith (fun x y => f x * g y) X Y).sum =
       ∑ i : Fin n, (X.map f)[i.val]?.getD 0*(Y.map g)[i.val]?.getD 0 := H
  rw [H',Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  have hX : i.val<X.length := by simp [hx,i.isLt]
  have hY : i.val<Y.length := by simp [hy,i.isLt]
  simp [readAt,hX,hY]

theorem physicalCell_of_checks {z : Parameters} (P : List Atom) (kv : List (ℕ×ℤ))
    {r : XTrack} {p : PTrack} {u : Input}
    (hC : 0<z.C) (hS : 0<z.S) (hB : 0≤z.b)
    (hAtoms : ∀ f∈P, 0≤f.old ∧ f.old<Q ∧ 0≤f.post ∧ f.post≤Q ∧ 0≤f.weight)
    (hX : LeftChecks z P kv r) (hY : RightChecks z P p) (hXY : SquareChecks z r p)
    (hx : coord z.C r.left≤u.1.val ∧ u.1.val≤coord z.C r.right)
    (hp : coord z.C p.left≤u.2.val ∧ u.2.val≤coord z.C p.right) :
    u.2.val^z.pPower*u.1.val^z.xPower+slopeB z.a*u.2.val^2-2*slopeB z.b*physicalCross P u ≤
      physicalPoly kv u.1+(u.2.val-u.1.val)*coeffU r.slope+errorE z.eps := by
  rcases hX with ⟨hr₀,hr,hr₁,_,hXLen,hXL,hDL,hDR⟩
  rcases hY with ⟨hp₀,hpp,hp₁,hYLen,hYL⟩
  have hA (i : Fin P.length) :
      0≤P[i].old ∧ P[i].old<Q ∧ 0≤P[i].post ∧ P[i].post≤Q ∧ 0≤P[i].weight :=
    hAtoms _ (List.getElem_mem i.isLt)
  have hL (i : Fin P.length) :
      leftOK z.C r.left r.right P[i].old P[i].weight (readAt r.atoms i) := by
    have h := all_zip_of_fin rfl hXLen hXL i
    simpa [readAt] using h
  have hR (i : Fin P.length) :
      rightOK z.C p.left p.right P[i].post (readAt p.atoms i) := by
    have h := all_zip_of_fin rfl hYLen hYL i
    simpa [readAt] using h
  have hPrice (x d : ℤ) (hd : d*z.S≤
      (kv.map fun v=>polyLower z.S z.C x (r.left+r.right) v.1 v.2).sum) :
      d*z.S≤∑ j : Fin kv.length,polyLower z.S z.C x (r.left+r.right) kv[j].1 kv[j].2 := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn] at hd
    exact hd
  rcases hXY with ⟨h00,h01,h10,h11⟩
  rw [dot_read hXLen hYLen] at h00 h01 h10 h11
  exact numerically_checked_cell (fun i : Fin P.length => P[i]) (fun j : Fin kv.length => kv[j])
    hC hS hB hr₀ hr hr₁ hp₀ hpp hp₁ hx hp hA hL hR (hPrice _ _ hDL) (hPrice _ _ hDR)
    h00 h01 h10 h11

theorem whole_checked_chart (z : Parameters) (P : List Atom) (kv : List (ℕ×ℤ))
    (xs : List XTrack) (ps : ℕ → PTrack)
    (hC : 0<z.C) (hS : 0<z.S) (hB : 0≤z.b)
    (hAtoms : ∀ f∈P, 0≤f.old ∧ f.old<Q ∧ 0≤f.post ∧ f.post≤Q ∧ 0≤f.weight)
    (hX : intervalChain xEnds z.C 0 xs=true) (hne : xs≠[])
    (hRows : ∀ r∈xs, LeftChecks z P kv r ∧ intervalChain (fun i=>pEnds (ps i)) z.C 0 r.panels=true ∧
       ∀ i∈r.panels, RightChecks z P (ps i) ∧ SquareChecks z r (ps i)) :
    ∃ ℓ : UnitInterval → ℝ, Measurable ℓ ∧ (∀ x, |ℓ x|≤100) ∧
      ∀ u : Input,
        u.2.val^z.pPower*u.1.val^z.xPower+slopeB z.a*u.2.val^2-2*slopeB z.b*physicalCross P u ≤
          physicalPoly kv u.1+(u.2.val-u.1.val)*ℓ u.1+errorE z.eps := by
  let cs := xs.map (scaleX z)
  have hCr : 0<(z.C:ℝ) := by exact_mod_cast hC
  have hc' : Chain 1 0 cs := by
    have hc := xChainReal z hC hX
    refine (show coord z.C z.C = 1 from div_self hCr.ne') ▸ ?_
    simpa only [coord,Int.cast_zero,zero_div] using hc
  have hne' : cs≠[] := by simpa [cs] using hne
  refine ⟨fun x=>slopeChoice x cs,slope_borel cs,slope_bounded (by norm_num) ?_,?_⟩
  · intro c hc
    obtain ⟨r,hMem,rfl⟩ := List.mem_map.mp hc
    exact xSlope z P kv (hRows _ hMem).1
  · intro u
    obtain ⟨c,hc,hl,hh,he⟩ := slope_select hc' hne' u.1 u.1.property.1 u.1.property.2
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    obtain ⟨hR,hP,hCells⟩ := hRows _ hr
    obtain ⟨i,hi,hI⟩ := intervalChain_unit hP hC u.2.property
    dsimp only
    rw [he]
    exact physicalCell_of_checks P kv hC hS hB hAtoms hR (hCells i hi).1 (hCells i hi).2 ⟨hl,hh⟩ hI

#print axioms dot_read
#print axioms physicalCell_of_checks
#print axioms whole_checked_chart
end Response.SATSign.DotMoment.NumericAxis

