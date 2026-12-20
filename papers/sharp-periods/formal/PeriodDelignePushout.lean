module

public import PeriodDeligneGeneric
public import PeriodAlgebraicBundleSupportedPull

@[expose] public section

/-! # An affine pushout specializes with exactly the base kernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePushout
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleSupportChange
open scoped AffineRings TensorProduct
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  {G:Diagram.Shape} {S:Rings K G} {T:Rings L G} {p:K→ₐ[ℂ]L} (v:Morphism p S T)
def Universal := ∀i,Pushout p (v.map i)
theorem precise (h:Universal v) (r:Surjective p) : DeligneSpecialize.Exact v := by
  intro i
  let A := S.R i
  let B := T.R i
  let f := v.map i
  let _ := p.toRingHom.toAlgebra
  let _ := ((ground L B).comp p).toRingHom.toAlgebra
  have : IsScalarTower ℂ K L := .of_algebraMap_eq fun x => (p.commutes x).symm
  have : IsScalarTower ℂ K B := .of_algebraMap_eq fun x => (((ground L B).comp p).commutes x).symm
  have : IsScalarTower K L B := .of_algebraMap_eq fun _ => rfl
  let g : A→ₐ[K]B := ⟨f.toRingHom,v.base i⟩
  have u := iso L g (h i).lift
  have d := DeligneTensor.tensor K L A r
  have e (a:A) : multiply L g ((DeligneTensor.right K L A).map a)=f a := by
    change multiply L g (1 ⊗ₜ[K] a)=f a
    rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul];rfl
  refine ⟨?_,r,fun a ha => d.kill a (u.1 ?_)⟩
  · intro b
    obtain ⟨c,rfl⟩ := u.2 b
    obtain ⟨a,rfl⟩ := d.onto c
    exact ⟨a,(e a).symm⟩
  rw [map_zero,e];exact ha

end SharpPeriods.DelignePushout


end

/-! ## Complex points of a diagram of affine pushouts form a Cartesian square -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePushout
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleSupportChange
open scoped AffineRings TensorProduct
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  {G:Diagram.Shape} {S:Rings K G} {T:Rings L G} {p:K→ₐ[ℂ]L} (v:Morphism p S T)
variable {Y:Type} [TopologicalSpace Y]
def pack (f:C(Y,AffineRings.Point K)) : K→ₐ[ℂ]C(Y,ℂ) where
  toFun x := ⟨fun y => f y x,(AffineRings.continuous_iff f).mp f.continuous x⟩
  map_one' := ContinuousMap.ext fun y => map_one (f y)
  map_mul' x z := ContinuousMap.ext fun y => map_mul (f y) x z
  map_zero' := ContinuousMap.ext fun y => map_zero (f y)
  map_add' x z := ContinuousMap.ext fun y => map_add (f y) x z
  commutes' c := ContinuousMap.ext fun y => (f y).commutes c
def out (g:K→ₐ[ℂ]C(Y,ℂ)) (y:Y) : AffineRings.Point K where
  toFun x := g x y
  map_one' := by rw [map_one];rfl
  map_mul' a b := by rw [map_mul];rfl
  map_zero' := by rw [map_zero];rfl
  map_add' a b := by rw [map_add];rfl
  commutes' c := by rw [g.commutes];rfl
def unpack (g:K→ₐ[ℂ]C(Y,ℂ)) : C(Y,AffineRings.Point K) :=
  ⟨out g,(AffineRings.continuous_iff _).mpr fun x => (g x).continuous⟩

theorem cartesian (h:Universal v) : v.Cartesian where
  unique i x y a b := by
    obtain ⟨_,_,u⟩ := (h i).lift ℂ (v.point i x) (T.projection i x) (v.projection i x)
    exact (u x ⟨rfl,rfl⟩).trans (u y ⟨b.symm,a.symm⟩).symm
  joins i P _ y z a := by
    have e : (pack z).comp (ground K (S.R i))=(pack y).comp p :=
      AlgHom.ext fun b => ContinuousMap.ext fun t => DFunLike.congr_fun (a t) b
    obtain ⟨w,⟨s,t⟩,_⟩ := (h i).lift C(P,ℂ) (pack z) (pack y) e
    exact ⟨unpack w,fun u => AlgHom.ext fun c => DFunLike.congr_fun (DFunLike.congr_fun t c) u,
      fun u => AlgHom.ext fun c => DFunLike.congr_fun (DFunLike.congr_fun s c) u⟩

end SharpPeriods.DelignePushout


end

/-! ## Natural changes of coordinates on a scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePushout
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleSupportChange
open scoped AffineRings TensorProduct
variable {K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
  {G:Diagram.Shape} {S:Rings K G} {T:Rings L G} {p:K→ₐ[ℂ]L} (v:Morphism p S T)
open CategoryTheory Schemes
open AlgebraicBundleCech (diagram)
variable {m:ℕ} {X Y Z W:Space} {a:X⟶affine K} {f:Y⟶X} {C:Cover X m}
   {b:Z⟶affine L} {g:W⟶Z} {D:Cover Z m}
   (t:CoverMap a f C b g D p) (A:Regions C f) (B:Regions D g)
def link : Morphism p (diagram A a) (diagram B b) where
  map := t.ring A B
  base l := DFunLike.congr_fun (t.ring_base A B l)
  square l l' r := DFunLike.congr_fun (t.ring_comm A B l l' (Cech.adj r).subset)
theorem geometric (e:AlgebraicBundleSupportedAtlas.Cartesian t) : Universal (link t A B) := e.pushout A B

structure Claims : Prop where
  base : ∀{K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {G:Diagram.Shape} {S:Rings K G} {T:Rings L G} {p:K→ₐ[ℂ]L} (v:Morphism p S T),
    Universal v → v.Cartesian ∧ (Surjective p → DeligneSpecialize.Exact v)
  geometric : ∀{K L:Type} [CommRing K] [CommRing L] [Algebra ℂ K] [Algebra ℂ L]
    {p:K→ₐ[ℂ]L} {m:ℕ} {X Y Z W:Space} {a:X⟶affine K} {f:Y⟶X} {C:Cover X m}
    {b:Z⟶affine L} {g:W⟶Z} {D:Cover Z m}
    (t:CoverMap a f C b g D p) (A:Regions C f) (B:Regions D g),
    AlgebraicBundleSupportedAtlas.Cartesian t → Universal (link t A B)
theorem verified : Claims := ⟨fun v h => ⟨cartesian v h,precise v h⟩,@geometric⟩

end SharpPeriods.DelignePushout
