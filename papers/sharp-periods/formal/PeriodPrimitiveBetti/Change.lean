module

public import PeriodSaitoNearby.Scalar

@[expose] public section

/-!
# Base change of primitive monodromy spaces and their denominators
-/

noncomputable section

namespace SharpPeriods.PrimitiveBetti

open Set Function Module
open KashiwaraGlue (Flag openStar openShriek)
open AdmissibleScalars (Expansion Respects extend)
open KashiwaraWeights (steps Chain)
open RelativeMonodromy (Relative)
open scoped Classical
set_option autoImplicit false

variable {K V L E : Type} [Field K] [Field L] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module L E]
  {l : ℕ} {c : Fin l → ℤ} {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L E}
  {A : End K V} {B : End L E} {M : Flag K V} {P : Flag L E} {f : V →+ E}


def space (W : Fin (l+1) → Submodule K V) (M : Flag K V) (c : Fin l → ℤ) (A : End K V) (i : Fin l) (j : ℕ) :=
  (W i.succ⊓M (c i+j)) ⊓ (W i.castSucc⊔M (c i-j-3)).comap (A^(j+1))

def low (W : Fin (l+1) → Submodule K V) (M : Flag K V) (c : Fin l → ℤ) (i : Fin l) (j : ℕ) :=
  (W i.succ⊓M (c i+j)) ⊓ (W i.castSucc⊔M (c i+j-1))

variable (v : Chain W c) (e : Chain U c) (a : Relative A W c M) (b : Relative B U c P)
  (i : Fin l) (j : ℕ)
include v e a b

theorem sends (h : Respects A B W U f) :
    MapsTo f (space W M c A i j) (space U P c B i j) ∧ MapsTo f (low W M c i j) (low U P c i j) := by
  have t := RelativeMonodromy.functorial a b f h.operator h.weights v.first v.last e.first v.strict.monotone
  have m (k : ℤ) : ∀ x∈W i.castSucc⊔M k,f x∈U i.castSucc⊔P k := by
    intro x p
    obtain ⟨s,hs,r,hr,rfl⟩ := Submodule.mem_sup.mp p
    rw [map_add]
    exact Submodule.add_mem_sup (h.weights _ hs) (t _ hr)
  have q (x : V) (n : ℕ) : (B^n) (f x)=f ((A^n) x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih,h.operator]
  refine ⟨fun x y => ⟨⟨h.weights _ y.1.1,t _ y.1.2⟩,?_⟩,fun _ y => ⟨⟨h.weights _ y.1.1,t _ y.1.2⟩,m _ _ y.2⟩⟩
  change (B^(j+1)) (f x)∈U i.castSucc⊔P (c i-j-3)
  rw [q]
  exact m _ _ y.2

theorem agrees (h : Expansion A B W U f) :
    SaitoNearby.Matches f (space W M c A i j) (space U P c B i j) ∧
    SaitoNearby.Matches f (low W M c i j) (low U P c i j) := by
  have t := sends v e a b i j h.forward
  exact ⟨h.subspaces _ _ t.1 (fun _ p => (sends e v b a i j p).1),
    h.subspaces _ _ t.2 (fun _ p => (sends e v b a i j p).2)⟩


end SharpPeriods.PrimitiveBetti
