module

public import PeriodPureDualKernel.Subbundle

@[expose] public section

/-! # The Hodge subbundle of the open curve from compact periods -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualKernel
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable {m:ℕ}{b:Fin m→Sect P}

open PureLinkDual (ann test)
open PureDualRows (Model)

def equations (e:Dual P Q)(b:Fin m→Sect P)(x:Point S):V Q x→ₗ[ℂ]Vec m:=
  LinearMap.pi fun i=>(e x).toLinearMap.flip (b i x)

theorem surj (e:Dual P Q){x:Point S}(t:LinearIndependent ℂ (fun i=>b i x)):
    Surjective (equations e b x):=by
  intro w
  obtain ⟨f,k⟩:=LinearMap.dualMap_surjective_of_injective t.fintypeLinearCombination_injective (dotProductBilin ℂ ℂ w)
  refine ⟨(e x).symm f,funext fun i=>?_⟩
  have l:=DFunLike.congr_fun k (Pi.single i 1)
  change f (∑j,(Pi.single i (1:ℂ):Vec m) j • b j x)=w ⬝ᵥ Pi.single i 1 at l
  change e x ((e x).symm f) (b i x)=w i
  rw [LinearEquiv.apply_symm_apply]
  simpa [Pi.single_apply] using l

theorem annihilates (e:Dual P Q)(b:Fin m→Sect P)(x:Point S):
    ann (e x) (RegularSections.span b x)=kernel (equations e b) x:=by
  ext v
  rw [PureLinkDual.test]
  change (∀y∈RegularSections.span b x,e x v y=0) ↔ equations e b x v=0
  constructor
  · exact fun p=>funext fun i=>p _ (Submodule.subset_span (mem_range_self i))
  intro p
  have w:RegularSections.span b x ≤(e x v).ker:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact congrFun p i
  exact w

variable {B}(v:Model M N e B b)
include v
theorem first:DeligneStrata.F N 1=kernel (equations e b):=by
  funext x
  change (N x).F 1=_
  rw [v.pairs.hodge,show (2:ℤ)-1=1 by decide,show (M x).F 1=RegularSections.span b x from congrFun v.marked.hodge x,annihilates]

variable [Smooth X.hom][UniversallyClosed X.hom]
theorem algebraic (D:PerversePeriods.Realization Q d):HodgeFlags.Step D.image (DeligneStrata.F N 1):=by
  rw [first v]
  apply step _ _ (fun x=>surj e (v.independent x))
  intro C
  choose A r _ using fun i j=>v.regular D C i j
  refine ⟨A,fun y=>?_⟩
  ext i j
  rw [LinearMap.toMatrix'_apply]
  exact (r i j y).symm

end SharpPeriods.PureDualKernel
end

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureDualKernel
open Schemes (Space Point)
open GeometricPeriods (Pair Image)
open AlgebraicBundle (Op)
open DeligneStrata (Structure)
open DeligneSystems (travel)
open PureFamilies (Dual Pairs)
open CompactRows (Motion High Move Flat atDisc)
open ProperPrimitives (route)
open BoundaryInvariance (Frame)
open MixedComparison (V)
open RegularSections (Sect)
open Hodge (Vec)
open Matrix
open scoped Schemes AffineRings
variable {S X:Space}[Smooth S.hom]{P Q:Pair S}
  {M:Structure P}{N:Structure Q}{e:Dual P Q}(h:Pairs M N e)
  {n:ℕ} (B:Motion P X n) {d:ℤ}{D:PerversePeriods.Realization Q d}
  {c:ℝ}(u:Frame D c)

variable {m:ℕ}{b:Fin m→Sect P}

open PureLinkDual (ann test)
open PureDualRows (Model)

structure Claims :Prop where
  kernel:∀{S:Space}[Smooth S.hom]{Q:Pair S}{m:ℕ}(a:∀s:Point S,V Q s→ₗ[ℂ]Vec m)(D:Image Q),
    (∀x,Surjective (a x))→ (∀C,Regular a D C)→HodgeFlags.Step D (PureDualKernel.kernel a)
  first:∀{S X:Space}[Smooth S.hom][Smooth X.hom][UniversallyClosed X.hom]{P Q:Pair S}
    {M:Structure P}{N:Structure Q}{e:Dual P Q}{n m:ℕ}{B:Motion P X n}{b:Fin m→Sect P},
    Model M N e B b→∀{d:ℤ}(D:PerversePeriods.Realization Q d),HodgeFlags.Step D.image (DeligneStrata.F N 1)

theorem verified :Claims where
  kernel:=@step
  first v _ D:=algebraic v D

end SharpPeriods.PureDualKernel
