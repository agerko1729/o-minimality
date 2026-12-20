module

public import PeriodTransverseBetti.Analytic
public import PeriodTransverseBetti.SmoothFiber

@[expose] public section

/-!
# Detection of both graph filtrations on the nearby stalks
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Detection of supported sections by their values over the zero fiber
-/

section n0zeroJet

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
open HodgeBundles
variable (t : SimpleZeros V g)
include t in
theorem multiple {v : Op.sections V M} (hz : ∀x : zeroSet V g,∀b : Dual M x.val,b.eval v=0) :
    ∃w,g • w = v := by
  have hp := (detected V g).mp t
  have _ := hp.1
  have _ := SpecializationAffine.reduced (R:=target V g)
  have _ := SpecializationSheaf.projective M V
  have _ := SpecializationSheaf.finite M V
  obtain ⟨n,s,hs⟩ := Module.Finite.exists_fin' (Op.ring V) (Op.sections V M)
  obtain ⟨a,ha⟩ := Module.projective_lifting_property s LinearMap.id hs
  have h' (i : Fin n) : g ∣ a v i := by
    apply (hp.2.zero _).mp
    apply RationalSections.ext
    intro q
    let y := q.comp (quotient V g)
    have hy := Op.mem V y
    have he : Op.value V g (Op.point V y)=0 := by
      rw [Op.value_eq _ _ hy,Op.char_point]
      change q (quotient V g g)=0
      rw [(hp.2.zero _).mpr (dvd_refl _),map_zero]
    obtain ⟨b,hb⟩ := dual_component M V hy ((LinearMap.proj i).comp a)
    rw [Op.char_point] at hb
    rw [map_zero]
    exact (hb v).symm.trans (hz ⟨_,hy,he⟩ b)
  choose u hu using h'
  refine ⟨s u,?_⟩
  rw [← map_smul,show g • u = a v from (funext hu).symm]
  exact LinearMap.congr_fun ha v

def jetValue (v : supported A) : Module.Dual ℂ (Dual M x.val) where
  toFun b := evaluate F V g A h x b v
  map_add' _ _ := by rw [map_add,LinearMap.add_apply]
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem jet_value (v : Op.sections V M) :
    jetValue F V g A h x (sectionMap A h v) = sectionValue v x.val :=
  LinearMap.ext fun b => read_eval F V g A h x b v

def InFiber (P : Part M) (v : supported A) :=
  ∀x : zeroSet V g,jetValue F V g A h x v ∈ (Map.fiber P.i x.val).range

include t in
theorem test_part (P : Part M) (w : supported A) :
    w ∈ (P.sections V).map (sectionMap A h) ↔ InFiber F V g A h P w := by
  constructor
  · rintro ⟨v,hv,rfl⟩ x
    rw [jet_value]
    exact (MixedComparison.sections_iff P v).mp hv _ x.prop.1
  obtain ⟨v,rfl⟩ := onto A h w
  intro hv
  obtain ⟨s,hs⟩ := SpecializationSheaf.split P V
  let a := Map.app P.i V.val
  let z := a.comp s - LinearMap.id
  have hz : P.sections V ≤ z.ker := by
    rintro _ ⟨u,rfl⟩
    exact sub_eq_zero.mpr (congrArg a (hs u))
  have _ := SpecializationSheaf.finite M V
  have _ := SpecializationSheaf.projective M V
  have he : sectionMap A h (z v)=0 := (kernel A h _).mpr (multiple V g t (by
    intro x b
    apply annihilates M V x.prop.1 P z hz _ b
    rw [←jet_value F V g A h]
    exact hv x))
  refine ⟨a (s v),⟨s v,rfl⟩,?_⟩
  change sectionMap A h (a (s v)-v)=0 at he
  rwa [map_sub,sub_eq_zero] at he

end n0zeroJet

/-!
## Detection of both graph filtrations on the nearby stalks
-/

section n0fjets

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology AlgebraicGeometry Schemes
open AlgebraicGeometry HodgeComparison HodgeSheaf
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
 [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : Connection M)
open TransverseSpecialization SpecializationRelative SpecializationPiece
attribute [local instance] HasDerivedCategory.standard
variable (V : Op X) (g : Op.ring V) (A : KM (F.affine V) g) (h : A.V 1 = ⊤)
  (x : zeroSet V g)
open HodgeBundles
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered F depth) (t : SimpleZeros V g)
abbrev weight (i : Fin (l+1)) := SpecializationPiece.induced A 1 (SpecializationFlags.weight B V i)
abbrev hodge (p : ℤ) := SpecializationPiece.induced A 1 (SpecializationFlags.order B V p)
def FilteredJets :=
  (∀i (w : supported A), w.val∈weight F V g A B i ↔ InFiber F V g A h (B.W i) w) ∧
  (∀p (w : supported A), w.val∈hodge F V g A B p ↔ InFiber F V g A h (B.G (p+1)) w) ∧
  (∀ (c : Fin l → ℤ) (r : ℤ),
    RelativeMonodromy.relative (N A 1) (weight F V g A B) c r = ⨆ (i : Fin l) (_ : c i≤r), weight F V g A B i.succ)

include t in
theorem filtered_jets : FilteredJets F V g A h B := by
  have _ := SpecializationSheaf.finite M V
  have aux (P : ℕ → Part M) (hP : Antitone (fun j => (P j).sections V)) (w : supported A) :
      w.val∈SpecializationPiece.induced A 1 (flag (fun j => (P j).sections V)) ↔ InFiber F V g A h (P 0) w := by
    change w ∈ (SpecializationPiece.induced A 1 _).comap (supported A).subtype ↔ _
    rw [←filtered A h _ hP (fun j => SpecializationSheaf.saturated _ V g)]
    exact test_part F V g A h t _ w
  refine ⟨fun i w => aux (fun _ => B.W i) (fun _ _ _ => le_rfl) w,fun p w => ?_,?_⟩
  · have hh := aux (fun j => B.G (p+j+1)) (SpecializationFlags.diagonal B V p) w
    simpa only [Nat.cast_zero,add_zero,hodge,SpecializationFlags.order] using hh
  exact fun c r => relative_zero (N A 1) (no_residue A h) _ _ _

variable (d : Derivation ℂ (Op.ring V) (Op.ring V)) {c : Op.ring V} (he : d g=1+c*g)
def Orders :=
  Bijective (expansion A d) ∧
  (∀ (w : Jet (supported A)) i, expansion A d w ∈ weight F V g A B i ↔ ∀j,InFiber F V g A h (B.W i) (w j)) ∧
  (∀ (w : Jet (supported A)) p, expansion A d w ∈ hodge F V g A B p ↔ ∀j : ℕ,InFiber F V g A h (B.G (p+j+1)) (w j))

include he in
theorem orders : Orders F V g A h B d := by
  have _ := SpecializationSheaf.finite M V
  have t := filtered_jets F V g A h B ((simple_iff V g).mpr ⟨d,c,he⟩)
  refine ⟨normal_form A h d he,fun w i => ?_,fun w p => ?_⟩
  · let K := fun _ : ℤ => (B.W i).sections V
    have hb (p : ℤ) : MapsTo ((F.affine V).apply d) (K (p+1)) (K p) := by
      rintro _ ⟨s,rfl⟩
      exact B.stable i V d s
    exact (order_full A h d he K (fun _ _ _ => le_rfl) hb (fun _ => SpecializationSheaf.saturated _ _ _) 0 w).trans
      (forall_congr' fun j => t.1 i (w j))
  let K := fun p : ℤ => (B.G (p+1)).sections V
  have hb (p : ℤ) : MapsTo ((F.affine V).apply d) (K (p+1)) (K p) := by
    rintro _ ⟨s,rfl⟩
    exact B.griffiths (p+1) V d s
  exact (order_full A h d he K (fun p q h => SpecializationFlags.down B V (by omega)) hb
    (fun _ => SpecializationSheaf.saturated _ _ _) p w).trans (forall_congr' fun j => t.2.1 (p+j) (w j))

end n0fjets

end
end SharpPeriods.TransverseBetti
