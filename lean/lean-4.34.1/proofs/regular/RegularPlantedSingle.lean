module

public import RegularPlantedWindow
public import RegularActualPort
public import RegularSpectrum
@[expose] public section

open Finset Filter Real Response.ER.Profile
open scoped Classical Topology
noncomputable section
namespace Response.Regular.PairingLimit.Planted
open Marked

def wordEmbedding (k d : ℕ) : GoodWord (Fin k) (d+1) ↪ Star k (d+1) :=
  ⟨Subtype.val,Subtype.val_injective⟩

def wordsEmbedding (k d : ℕ) : TwoWords (Fin k) d ↪ Star k (d+1) × Star k (d+1) :=
  ⟨fun x => (x.1.val,x.2.val),fun _ _ h => Prod.ext
    (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))⟩

def singleTilt (k d : ℕ) (p : ℝ) (η : ℕ → ℝ) (N : ℕ) :=
  windowTilt (d+1) N (wordEmbedding k d)
    (Mesh.Chart.window (Slot.singlePort (C:=Fin k)) (fun w => starLaw p w.val) N (η N))
    (exp (N*Low.rate k (d+1) p) * singleConstant k d p)

def pairTilt (k d : ℕ) (p : ℝ) (η : ℕ → ℝ) (N : ℕ) :=
  windowTilt (d+1) N (wordsEmbedding k d)
    (Mesh.Chart.window (wordPorts (C:=Fin k)) (pairedLaw p) N (η N))
    (exp (N*(2*Low.rate k (d+1) p)) * pairConstant k d p)

end Response.Regular.PairingLimit.Planted
