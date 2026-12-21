module

public import BookSingleSurvivalMarkedAverage
@[expose] public section

/-! # Uniform leftover depth on every retained witness path -/
namespace JSP960.BookSingleSurvival.DepthReady

open Set
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity
open Catalog PriorCompetition SeedAndAncestors PathLayout
open LayoutDegrees PreparedWitness PreparedCalibration SiteReady
open scoped ENNReal

universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _

theorem depth_nonneg {B : ℝ} (hB : 0 ≤ B) (n : ℕ) :
    0 ≤ depthEnvelope B n := by unfold depthEnvelope; positivity

theorem depth_step {B : ℝ} (hB : 0 ≤ B) (n : ℕ)
    (hn : 2*B ≤ (n:ℝ)+2) : depthEnvelope B (n+1) ≤ depthEnvelope B n := by
  unfold depthEnvelope
  rw [show n+1+1 = (n+1)+1 by rfl, Nat.factorial_succ (n+1)]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : 0 < (Nat.factorial (n+1):ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
  have hn' : 2*B ≤ (n:ℝ)+1+1 := by linarith
  apply (div_le_div_iff₀ (mul_pos (by positivity) hf) hf).mpr
  calc
    (2*B)^n*(2*B)*(Nat.factorial (n+1):ℝ) ≤
        (2*B)^n*((n:ℝ)+1+1)*(Nat.factorial (n+1):ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) hf.le
    _ = (2*B)^n*(((n:ℝ)+1+1)*(Nat.factorial (n+1):ℝ)) := by ring

theorem depth_mono_after {B : ℝ} (hB : 0 ≤ B) {m n : ℕ}
    (hm : 2*B ≤ (m:ℝ)+2) (hn : m ≤ n) :
    depthEnvelope B n ≤ depthEnvelope B m := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    exact (depth_step hB n (hm.trans (by
      exact add_le_add_left (Nat.cast_le.mpr hmn) 2))).trans ih

/-- Past the stated count cutoff, every extra unit of raw query fuel
improves the deterministic truncation bound by a factor at least two. -/
theorem depth_geometric_after {B : ℝ} (hB : 0 ≤ B) {m : ℕ}
    (hm : 4*B ≤ (m:ℝ)+2) (j : ℕ) :
    depthEnvelope B (m+j) ≤ (1/2:ℝ)^j * depthEnvelope B m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hhalf : depthEnvelope B (m+j+1) ≤ (1/2:ℝ)*depthEnvelope B (m+j) := by
      let n := m+j
      change depthEnvelope B (n+1) ≤ (1/2:ℝ)*depthEnvelope B n
      unfold depthEnvelope
      rw [Nat.factorial_succ (n+1)]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, mul_div_assoc']
      have hf : 0 < (Nat.factorial (n+1):ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
      have hn : (m:ℝ) ≤ (n:ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
      have h := (div_le_div_iff₀ (mul_pos (by positivity) hf) hf).mpr
        (show (2*B)^n*(2*B)*(Nat.factorial (n+1):ℝ) ≤
          ((1/2:ℝ)*(2*B)^n)*(((n:ℝ)+1+1)*(Nat.factorial (n+1):ℝ)) by
          have hb : 2*B ≤ (1/2:ℝ)*((n:ℝ)+1+1) := by linarith
          calc
            _ ≤ ((2*B)^n*((1/2:ℝ)*((n:ℝ)+1+1)))*(Nat.factorial (n+1):ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hf.le
            _ = _ := by ring)
      exact h
    rw [Nat.add_succ,pow_succ, mul_assoc]
    calc
      _ ≤ (1/2:ℝ)*depthEnvelope B (m+j) := hhalf
      _ ≤ (1/2:ℝ)*((1/2:ℝ)^j*depthEnvelope B m) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

theorem path_slot_depth (r : Root) (focus : Finset (HostEdge g))
    (p : List (OfferType os)) (hp : p.length ≤ L+1) (i : Fin p.length) :
    (addressAt (rootCall (L:=L) r focus) p i).1.history.back.length = i.1 := by
  have hcap : (p.take i.1).length ≤ L := by simp [List.length_take]; omega
  have htake : (p.take i.1).length = i.1 := by
    rw [List.length_take,min_eq_left (Nat.le_of_lt i.2)]
  change (follow (rootCall (L:=L) r focus) (p.take i.1)).history.back.length = _
  rw [follow_history _ _ (by simpa [rootCall,History.empty] using hcap)]
  simp [rootCall,History.empty,htake]

theorem site_residual_ge [Fintype Root] [DecidableEq Root]
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) (fuel R : ℕ)
    (hL : (X.stem++X.left).length ≤ R) (hW : (X.stem++X.right).length ≤ R)
    (c : Call Root g os L) (hc : c ∈ sites X focus) :
    fuel - R + 1 ≤ childFuel c fuel + 1 := by
  classical
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
  have hh : (X.clock focus i).1.history.back.length < R := by
    rcases Layout.clock_on_path X focus i with ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [hj,path_slot_depth X.r (focus X.r) _ X.hLeft]
      exact j.2.trans_le hL
    · rw [hj,path_slot_depth X.s (focus X.s) _ X.hRight]
      exact j.2.trans_le hW
  unfold childFuel
  omega

theorem all_sites_depth_margin [Fintype Root] [DecidableEq Root]
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g)) (fuel R : ℕ)
    (hL : (X.stem++X.left).length ≤ R) (hW : (X.stem++X.right).length ≤ R)
    {B D α γ : ℝ} (hB : 0 ≤ B) (hD : 0 < D)
    (hN : 2*B ≤ ((fuel-R+1 : ℕ):ℝ)+2)
    (hPair : Real.exp α/(1-α) + B*depthEnvelope B (fuel-R+1) / benchmark D 1 ≤ γ)
    (hFail : α + depthEnvelope B (fuel-R+1) ≤ 1/4) :
    ∀ c ∈ sites X focus,
      let E := depthEnvelope B (childFuel c fuel + 1)
      Real.exp α/(1-α) + B*E / benchmark D 1 ≤ γ ∧ α + E ≤ 1/4 := by
  intro c hc
  have hh := depth_mono_after hB hN (site_residual_ge X focus fuel R hL hW c hc)
  have hbb := benchmark_pos hD.le (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨(add_le_add_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh hB) hbb.le) _).trans hPair,
    (add_le_add_right hh _).trans hFail⟩

/-- One cavity budget validates every short retained template and
each long cutoff path at its exact full-scanner remaining depth, and
also the entire all-positive first-level block rectangle. -/
theorem all_actual_calibration [Fintype Root] [DecidableEq Root]
    {fuel d : ℕ} (hCap : fuel ≤ L+1) (hFuel : 0 < fuel) (hd : 0 < d)
    (tags : List Root) (f : Root → Finset (HostEdge g)) (hf : ∀ r, (f r).card = 1)
    (hw : ∀ a ∈ os.toFinset, Eligible g a)
    (C : BookPrivateCavity.Catalog (E := CutEdge g)
      (T := CutFace os.toFinset)) (hC : C = physicalCatalog g os.toFinset hw)
    (M : C(ClockWindow, (CutEdge g × CutFace os.toFinset) → ℝ))
    (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (hV : C.pairedOnUnit (extendMap M))
    (hchild : ∀ e a, a ∈ C.offers e → ((C.offers (C.left e a)).erase a).Nonempty)
    {D α B γ : ℝ} (hD : 0 < D) (hα : α < 1) (hB₀ : 0 ≤ B)
    (hB : ∀ e, (C.offers e).card ≤ B)
    (hwin : ∀ s ∈ Icc 0 (normalizedFinalTime D), ‖incZ C M D s‖+‖incU C M D s‖ ≤ α)
    (hγ : 0 ≤ γ) (hγsq : γ^2 ≤ (9:ℝ)/8)
    (hN : 2*B ≤ ((fuel-d+1 : ℕ):ℝ)+2)
    (hPair : Real.exp α/(1-α) + B*depthEnvelope B (fuel-d+1) / benchmark D 1 ≤ γ)
    (hFail : α + depthEnvelope B (fuel-d+1) ≤ 1/4)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    (∀ X : Layout Root os L, (X.stem++X.left).length ≤ d → (X.stem++X.right).length ≤ d →
       ∀ get : Address Root g os L → ℝ,
       pathConditions get fuel (rootCall X.r (f X.r)) t (X.stem++X.left) →
       pathConditions get fuel (rootCall X.s (f X.s)) t (X.stem++X.right) →
       SiteCalibrated X f D fuel) ∧
     (∀ i : ConcreteBlocks.Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
       FirstKeep.law (g:=g) (L:=L) i (ConcreteBlocks.blockKeep tags f (fuel-1) t i)) := by
  constructor
  · intro X hL hR get hLeft hRight
    have hRoot (r : Root) : Regular (physicalCall (rootCall (L:=L) (os:=os) r (f r))) := by
      exact Or.inl ⟨rfl,by simpa [physicalCall,physicalFocus,rootCall] using hf r⟩
    exact actual_site_calibration hw X f hCap (hRoot X.r) (hRoot X.s) hLeft hRight C hC M hM hV
      hchild hD hα hB₀ hB hwin hγ hγsq (fun c hc _ =>
        all_sites_depth_margin X f fuel d hL hR hB₀ hD hN hPair hFail c hc)
  · have hdepth := depth_mono_after hB₀ hN (show fuel-d+1 ≤ fuel-1+1 by omega)
    have hFinal : α + depthEnvelope B (fuel-1+1) ≤ 1/4 :=
      (add_le_add_right hdepth _).trans hFail
    exact FirstKeep.all_blocks_retained hw tags f (fun r _ => (hf r).le)
      (fuel-1) (by omega) C hC M hM hV hD hB₀ hB hwin hFinal ht

end
end JSP960.BookSingleSurvival.DepthReady

