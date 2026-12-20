module

public import PeriodBoundaryUnion.Sites

@[expose] public section

/-!
# Weight and Hodge filtrations at all indices
-/

namespace SharpPeriods.BoundaryUnion

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Canonical bottom weight and first Hodge step after the base change
-/

section d53maps

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (affine Point along specMap)
open BoundaryCanonical (Probe intrinsic)
open DeligneRationalCurves (Points)
open BoundaryRational (Site)
variable {S X Y:Schemes.Space}[Smooth S.hom]{p:X⟶S}{i:Y⟶X}
  {B ι:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]{L:ι→BoundarySum.Line B}
  {f:affine B⟶S}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
local notation "F" => BoundaryComponents.models L
local notation "U" => family b j
variable (q:BoundaryComponents.Cover L (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))

namespace Model
variable {q x H}(Z:Model q x H)
open BoundaryRational.Model (lifted transfer transfer_back)
local notation "A" => D (q:=q) (H:=H)
local notation "d" => transfer (p:=p) (i:=i) (f:=f) (x:=x)
local notation "C" => lifted (p:=p) (i:=i) (f:=f) (x:=x)
local notation "I" => inside (q:=q) (H:=H)
theorem projected (k:ι)(v:((F) k).V x):
    d (q.image 1 x k v)=H.compare (Z.cover.project I k v):=by
  have h:=q.image_eq 1 x k v
  rw [BoundaryComponents.retracts] at h
  let w:=pull 1 (Z.cover.t.d k) v
  have a:=Z.through (Z.cover.norm.symm w)
  rw [LinearEquiv.apply_symm_apply] at a
  exact (congrArg (d) h).trans a

variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
local notation "T" => BoundaryComponents.system L b j q
abbrev initial (k:ι)(v:Bool):=if v then MarkedScheme.upper (L k).M x else MarkedScheme.bottom (L k).M x
abbrev chosen (v:Bool):=if v then (T).G 1 x else (T).W 1 x
omit [Smooth S.hom] in
theorem choice (v:Bool):chosen (q:=q) (x:=x) v=⨆k,(initial (L:=L) (x:=x) k v).map
    ((BoundaryComponents.map L b j q k).field x):=by cases v <;>rfl

omit [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left][DiscreteTopology ι][Fintype ι] in
theorem initial_eq (k:ι)(v:Bool):initial (L:=L) (x:=x) k v=
    ((Z.probes k).sub v).map (MarkedScheme.read (L k).M x).toLinearMap:=by
  cases v <;>rfl

set_option maxHeartbeats 750000 in
include Z in
theorem agrees (v:Bool):
    (chosen (q:=q) (x:=x) v).map (d).toLinearMap=(intrinsic H.marking v).map H.compare.toLinearMap:=by
  erw [choice,Z.cover.projected I,Submodule.map_iSup,Submodule.map_iSup]
  refine iSup_congr fun k=>?_
  have e (a:((F) k).V x):
      d ((BoundaryComponents.map L b j q k).field x (MarkedScheme.read (L k).M x a))=
        H.compare (Z.cover.project I k a):=by
    exact (congrArg (d) (BoundaryComponents.value L b j q x k a)).trans (Z.projected k a)
  rw [Z.initial_eq]
  ext a
  constructor
  · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,(e z).symm⟩
  rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,e z⟩
end Model

end d53maps

/-!
## Weight and Hodge filtrations at all indices
-/

section d53can

open DeligneTate (weight flag)
open MarkedWeights (centers)
open AdmissibleGraded (level)
variable {V:Type}[AddCommGroup V][Module ℂ V](J:Submodule ℂ V)
theorem two (k:ℤ):weight J k=level ![⊥,J,⊤] centers k:=by
  unfold weight level
  split_ifs with h g
  · exact (bot_unique (iSup₂_le fun i hi => by fin_cases i <;> simp [MarkedWeights.centers] at hi <;> omega)).symm
  · refine le_antisymm (le_iSup₂ (f:=fun i (_ : MarkedWeights.centers i≤k) => (![⊥,J,⊤] : Fin 3→_) i.succ) (0:Fin 2)
      (show 0≤k by omega)) (iSup₂_le fun i hi => ?_)
    fin_cases i
    · exact le_refl _
    change 2≤k at hi
    omega
  exact (top_unique (le_iSup₂ (f:=fun i (_ : MarkedWeights.centers i≤k) => (![⊥,J,⊤] : Fin 3→_) i.succ) (1:Fin 2)
    (show 2≤k by omega))).symm
open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (affine Point along specMap)
open BoundaryCanonical (Probe intrinsic)
open DeligneRationalCurves (Points)
open BoundaryRational (Site)
variable {S X Y:Schemes.Space}[Smooth S.hom]{p:X⟶S}{i:Y⟶X}
  {B ι:Type}[CommRing B][Algebra ℂ B][Smooth (affine B).hom]
  [TopologicalSpace ι][DiscreteTopology ι][Fintype ι]{L:ι→BoundarySum.Line B}
  {f:affine B⟶S}
local notation "b" => Schemes.pr₂ p f
local notation "j" => Schemes.pullMap p f i
local notation "F" => BoundaryComponents.models L
local notation "U" => family b j
variable (q:BoundaryComponents.Cover L (Schemes.pr₂ p f) (Schemes.pullMap p f i))(x:Point (affine B))(H:Site p i (along f x))

namespace Model
variable {q x H}(Z:Model q x H)
open BoundaryRational.Model (lifted transfer transfer_back)
local notation "A" => D (q:=q) (H:=H)
local notation "d" => transfer (p:=p) (i:=i) (f:=f) (x:=x)
local notation "C" => lifted (p:=p) (i:=i) (f:=f) (x:=x)
omit [Smooth (affine B).hom] in
include Z in
theorem ready:BoundaryCanonical.Ready H.marking:=by
  let _:=Z.finite
  exact Z.cover.ready (inside (q:=q) (H:=H))
end Model

variable {y:Point S}{K:Site p i y}
abbrev W (r:BoundaryCanonical.Ready K.marking)(k:ℤ):=(r.mixed.W k).map K.compare.toLinearMap
abbrev G (r:BoundaryCanonical.Ready K.marking)(k:ℤ):=(r.mixed.F k).map K.compare.toLinearMap
namespace Model
variable {q x H}(Z:Model q x H)
open BoundaryRational.Model (transfer)
local notation "d" => transfer (p:=p) (i:=i) (f:=f) (x:=x)
variable [LocallyOfFiniteType X.hom][CompactSpace X.left][IsClosedImmersion i.left]
local notation "T" => BoundaryComponents.system L b j q
local notation "J" => chosen (q:=q) (x:=x)

include Z in
theorem canonical (r:BoundaryCanonical.Ready H.marking)(k:ℤ):
    (level (BoundaryMixed.weights T x) centers k).map (d).toLinearMap=W r k ∧
    ((T).G k x).map (d).toLinearMap=G r k:=by
  have a:level (BoundaryMixed.weights T x) centers k=weight (J false) k:=(two (J false) k).symm
  have c:(T).G k x=flag (J true) k:=rfl
  erw [a,c]
  change (weight (J false) k).map _=(weight (intrinsic H.marking false) k).map _ ∧
    (flag (J true) k).map _=(flag (intrinsic H.marking true) k).map _
  constructor
  · unfold weight
    split_ifs
    · erw [Submodule.map_bot,Submodule.map_bot]
    · exact Z.agrees false
    erw [Submodule.map_top,Submodule.map_top,LinearMap.range_eq_top.mpr (d).surjective,LinearMap.range_eq_top.mpr H.compare.surjective]
  unfold flag
  split_ifs
  · erw [Submodule.map_top,Submodule.map_top,LinearMap.range_eq_top.mpr (d).surjective,LinearMap.range_eq_top.mpr H.compare.surjective]
  · exact Z.agrees true
  erw [Submodule.map_bot,Submodule.map_bot]
end Model

end d53can

end
end SharpPeriods.BoundaryUnion
