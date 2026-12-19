module

public import PeriodAffineSphere.Comparison

public import PeriodAffineSphere.Character
public import PeriodAffineSphere.Cover
public import PeriodSchemes.Displayed
public import PeriodSphere.Section

@[expose] public section

/-!
# Continuous lifts of the real sphere to the complex points of the scheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere Cycles.Transport CategoryTheory
open scoped AffineRings Schemes
variable {a n q : ℕ} (P : System a n q)

abbrev mark := Schemes.cut (⊤ : Ideal P.CoverRing)
abbrev proj := Single.projection (R := P.CoverRing) (K a)
abbrev family := Schemes.bundle (proj P) (baseFrame a) (mark P)
abbrev Surface := P.branch × ↥(Sphere.sphere n)

def locus (z : Surface P) := read (P.lift.map z)

theorem locus_mem (z : Surface P) : P.system (read z.1.val) (locus P z) = 1 := P.lift.mem z.1 z.2

def atPoint (z : Surface P) := character P (read z.1.val) (locus P z) (locus_mem P z)

theorem displays (z : Surface P) :
    (frame P).store (atPoint P z) = write (Fin.append (read z.1.val) (locus P z)) := display P _

theorem over_base (z : Surface P) :
    (baseFrame a).store ((atPoint P z).comp (IsScalarTower.toAlgHom ℂ (K a) P.CoverRing)) = z.1.val := by
  rw [atPoint,apply_base,base_store]
  exact write_read _

theorem continuous_point : Continuous (atPoint P) := by
  apply (Topology.IsEmbedding.subtypeVal.comp (Schemes.displayHomeo (frame P)).isEmbedding).continuous_iff.mpr
  change Continuous (fun z : Surface P => (frame P).store (atPoint P z))
  simp only [displays]
  apply (write_continuous _).comp
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (continuous_apply i).comp ((read_continuous _).comp (continuous_subtype_val.comp continuous_fst))
  | right i =>
    simp only [Fin.append_right]
    exact (continuous_apply i).comp ((read_continuous _).comp P.lift.map.continuous)

def lift : Sphere.Lift (family P) P.branch (Sphere.sphere n) where
  map := ⟨fun z => Schemes.specMap (atPoint P z),(Schemes.affineHomeo _).continuous.comp (continuous_point P)⟩
  mem t x := by
    let b := (atPoint P (t,x)).comp (IsScalarTower.toAlgHom ℂ (K a) P.CoverRing)
    have he : Schemes.specMap (atPoint P (t,x)) ≫ proj P = Schemes.specMap b := (Schemes.spec_comp _ _).symm
    change (baseFrame a).store (Schemes.algebraMapOf (Schemes.specMap (atPoint P (t,x)) ≫ proj P)) = _
    rw [he,show Schemes.algebraMapOf (Schemes.specMap b) = b from Schemes.affineEquiv.left_inv b]
    exact over_base P (t,x)

def cycle (s : P.branch) := (lift P).classAt s (signedClass n)

theorem travel {s t : Sphere.Space a} (γ : Path s t) (hγ : ∀ i, γ i ∈ P.branch)
    (hs : s ∈ P.branch) (ht : t ∈ P.branch) :
    (family P).Travels γ (singular n) (cycle P ⟨s,hs⟩) (cycle P ⟨t,ht⟩) :=
  (lift P).transport γ hγ hs ht _
end SharpPeriods.AlgSphere
