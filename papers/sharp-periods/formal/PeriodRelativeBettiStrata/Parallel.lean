module

public import PeriodRelativeBettiStrata.Lift
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

/-!
# Products of whole fibers obtained by lifting contractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set unitInterval
open scoped Classical

variable {B X Y : Type} [TopologicalSpace X] [TopologicalSpace B]

abbrev Pull (u : X → Y) (g : B → Y) := {z : B × X // u z.2 = g z.1}

/-- A trivialization over a parameter space mapping to the base. -/
structure Parallel (u : X → Y) (g : B → Y) (s : Y) where
  e : ∀ b, Fiber u s ≃ Fiber u (g b)
  forward : Continuous fun z : B × Fiber u s => (e z.1 z.2).1
  reverse : Continuous fun z : Pull u g => (e z.1.1).symm ⟨z.1.2,z.2⟩

variable {u : X → Y} {g : B → Y} {s : Y}

def changeFiber {t : Y} (h : s = t) : Fiber u s ≃ Fiber u t where
  toFun z := ⟨z.1,z.2.trans h⟩
  invFun z := ⟨z.1,z.2.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Isotopy.finish {a : B × I → Y} (F : Isotopy u a)
    (hs : ∀ b, a (b,0) = s) (ht : ∀ b, a (b,1) = g b) : Parallel u g s where
  e b := ((changeFiber (hs b).symm).trans (F.e (b,1))).trans (changeFiber (ht b))
  forward := F.go (continuous_fst.prodMk continuous_const) (continuous_subtype_val.comp continuous_snd) _
  reverse := (F.back (continuous_subtype_val.fst.prodMk continuous_const) continuous_subtype_val.snd _).subtype_mk _

namespace Parallel

variable (P : Parallel u g s)

def iso (b : B) : Fiber u s ≃ₜ Fiber u (g b) where
  toEquiv := P.e b
  continuous_toFun := (P.forward.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  continuous_invFun := P.reverse.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk (fun x => x.2))

def product : B × Fiber u s ≃ₜ Pull u g where
  toFun z := ⟨(z.1,(P.e z.1 z.2).1),(P.e z.1 z.2).2⟩
  invFun z := (z.1.1,(P.e z.1.1).symm ⟨z.1.2,z.2⟩)
  left_inv z := Prod.ext rfl ((P.e z.1).symm_apply_apply z.2)
  right_inv z := Subtype.ext (Prod.ext rfl (congrArg Subtype.val ((P.e z.1.1).apply_symm_apply ⟨z.1.2,z.2⟩)))
  continuous_toFun := (continuous_fst.prodMk P.forward).subtype_mk _
  continuous_invFun := continuous_subtype_val.fst.prodMk P.reverse

end Parallel

def unroll [TopologicalSpace Y] (h : Continuous u) (V : Set Y) :
    Pull u ((↑) : V → Y) ≃ₜ ↥(u ⁻¹' V) where
  toFun z := ⟨z.1.2,(congrArg (· ∈ V) z.2).mpr z.1.1.2⟩
  invFun z := ⟨(⟨u z.1,z.2⟩,z.1),rfl⟩
  left_inv z := Subtype.ext (Prod.ext (Subtype.ext z.2) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := (((h.comp continuous_subtype_val).subtype_mk _).prodMk continuous_subtype_val).subtype_mk _

theorem expand [ContractibleSpace B] (b : B) :
    (ContinuousMap.const B b).Homotopic (ContinuousMap.id B) := by
  obtain ⟨c,h⟩ := id_nullhomotopic B
  let p := PathConnectedSpace.somePath b c
  have he : (ContinuousMap.const B b).Homotopic (ContinuousMap.const B c) :=
    ⟨⟨⟨fun x => p x.1,p.continuous.comp continuous_fst⟩,fun _ => p.source,fun _ => p.target⟩⟩
  exact he.trans h.symm

def injectProduct [ContractibleSpace B] (b : B) : ContinuousMap.HomotopyEquiv X (B × X) where
  toFun := ⟨fun x => (b,x),continuous_const.prodMk continuous_id⟩
  invFun := ⟨Prod.snd,continuous_snd⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := (expand b).prodMap (ContinuousMap.Homotopic.refl (ContinuousMap.id X))

def Parallel.inclusion [ContractibleSpace B] (P : Parallel u g s) (b : B) :
    ContinuousMap.HomotopyEquiv (Fiber u (g b)) (Pull u g) :=
  ((P.iso b).symm.toHomotopyEquiv.trans (injectProduct b)).trans P.product.toHomotopyEquiv

theorem Parallel.inclusion_eq [ContractibleSpace B] (P : Parallel u g s) (b : B) (x : Fiber u (g b)) :
    (P.inclusion b).toFun x = ⟨(b,x.1),x.2⟩ := by
  apply Subtype.ext
  change (b,((P.e b) ((P.e b).symm x)).1) = _
  rw [Equiv.apply_symm_apply]

end SharpPeriods.RelativeBetti.Strata
