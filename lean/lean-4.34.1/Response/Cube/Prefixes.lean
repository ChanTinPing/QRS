module

public import Response.Cube.Fuel
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal.Clock
open Spine

variable {d n m k : ℕ} {K W : Finset (Edge d)} {x : K → ℝ} {t : ℝ}
    {ρ : Ranking K} {U : Finset (EventSlot d)} {ω : Outcome d}
    {B : W → RowData d (n+1) (m+1)}
    {L : ∀ q : U, kids q.val → RowData d n (d-2)}

def location (upper : m+1 ≤ d) (ρ : Ranking K)
    (g : ∀ q : U, Descent B x q.val (L q)) :
    (Σ q : U, kids q.val × Code d k) → W × Code d (k+1) := fun z =>
  let q := z.1
  let a : kids q.val := ⟨lastKid ρ q.val,last_mem ρ q.val⟩
  (⟨q.val.1,(g q).owner⟩,codeHead upper (g q).idx ((g q).label z.2.1) ((g q).label a) z.2.2)

theorem location_inj (upper : m+1 ≤ d) (ρ : Ranking K)
    (g : ∀ q : U, Descent B x q.val (L q)) :
    Function.Injective (location (k:=k) upper ρ g) := by
  rintro ⟨q,e,c⟩ ⟨r,f,b⟩ h
  have owner : (⟨q.val.1,(g q).owner⟩ : W) = ⟨r.val.1,(g r).owner⟩ := congrArg Prod.fst h
  have hdr := congrFun (congrArg Prod.snd h) 0
  simp only [location,codeHead,Fin.cons_zero,Prod.mk.injEq] at hdr
  have idx : (g q).idx = (g r).idx := Fin.ext (congrArg (fun z : Fin d => z.val) hdr.1)
  have eq : q = r := by
    apply Subtype.ext
    apply Prod.ext (congrArg Subtype.val owner)
    rw [← (g q).slot,← (g r).slot,owner,idx]
  subst r
  have ef := (g q).label.injective hdr.2.1
  have cb : c = b := by
    funext i
    simpa only [location,codeHead,Fin.cons_succ] using congrFun (congrArg Prod.snd h) i.succ
  rw [ef,cb]

def Entered (ρ : Ranking K) (x : K → ℝ) (B : W → RowData d (n+1) (m+1))
    (t : ℝ) (ω : Outcome d) (q : EventSlot d) :=
  ∃ F, Cursor ρ B t ω F ∧ q ∈ F ∧
    ∀ j ∈ F, j ≠ q → value x (lastKid ρ q) < value x (lastKid ρ j)

theorem layer_step (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d) (h : k ≤ n)
    (g : ∀ q : U, Descent B x q.val (L q)) (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (seen : ∀ q : U, Entered ρ x B t ω q.val) :
    ∑ q : U, layer hd le_rfl x (L q) t k ≤ layer hd hm x B t (k+1) := by
  let a := fun z : Σ q : U, kids q.val × Code d k =>
    fee x (L z.1) t z.2.1 (Route.build hd le_rfl h z.2.2)
  let b := fun z : W × Code d (k+1) =>
    fee x B t z.1 (Route.build hd hm (Nat.succ_le_succ h) z.2)
  have sub : ∑ z, a z ≤ ∑ z, b z := by
    apply sum_inject _ (location_inj upper ρ g) _ _ (fun _ => fee_nn _ _ _ _ _)
    rintro ⟨q,e,c⟩
    obtain ⟨_,cursor,mem,first⟩ := seen q
    exact step_fee hd hm upper h (g q) ord known ready cursor mem first e c
  rw [Fintype.sum_sigma,Fintype.sum_prod_type] at sub
  simpa only [Fintype.sum_prod_type,layer,dite_eq_left h,dite_eq_left (Nat.succ_le_succ h),a,b] using sub

theorem fuel_step (hd : 4 ≤ d) (hm : d-2 ≤ m+1) (upper : m+1 ≤ d)
    (g : ∀ q : U, Descent B x q.val (L q)) (ord : x ∈ bin t ρ) (known : W ⊆ K)
    (ready : ∀ e : W, (B e).ready ρ x e.val t)
    (seen : ∀ q : U, Entered ρ x B t ω q.val) :
    (∑ q : U, fuel hd le_rfl x (L q) t) + layer hd hm x B t 0 ≤ fuel hd hm x B t := by
  unfold fuel
  rw [Finset.sum_range_succ' (layer hd hm x B t),Finset.sum_comm]
  exact add_le_add (Finset.sum_le_sum fun k hk =>
    layer_step hd hm upper (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) g ord known ready seen) le_rfl

end Response.Cube.Ideal.Clock
