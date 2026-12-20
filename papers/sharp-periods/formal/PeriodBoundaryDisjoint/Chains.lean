module

public import PeriodBoundaryPinching.Theorem

@[expose] public section

/-!
# Continuous component retractions on a pair
-/

namespace SharpPeriods.BoundaryDisjoint

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## Relative singular chains on disjoint parts in arbitrary degree
-/

section d50gen

open scoped Classical Simplicial
open Opposite
open Cycles.Chains (Delta Simp)
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]{A:Set X}{B:Set Y}

variable (R:Type)[CommRing R]
abbrev point (A:Set X){n:ℕ}(u:Simp X n):Relative.base R ⟶ ((chainFunctor R).obj (pair A)).X n:=
  Relative.generator (singularPair (pair A)) R n
  ((TopCat.toSSetObjEquiv _ _).symm u)

theorem projection {n:ℕ}(u:Simp X n)(f:pair A⟶pair B):
    point R A u ≫ ((chainFunctor R).map f).f n=point R B (f.hom.right.hom.comp u):=by
  let t:singularPair (pair A) ⟶ singularPair (pair B):=singularPairs.map f
  let i:Relative.points (singularPair (pair A)) n:=(TopCat.toSSetObjEquiv _ _).symm u
  change Relative.generator _ _ _ i ≫ (Zero.chains t R).f n=Relative.generator _ _ _ (t.hom.right.app _ i)
  have he:(SSet.chainComplexMap t.hom.right (Relative.base R)).f n ≫ Relative.project _ R n =
      Relative.project _ R n ≫ (Zero.chains t R).f n :=
    HomologicalComplex.congr_hom (proj_natural _ t) n
  unfold Relative.generator
  rw [Category.assoc,←he,←Category.assoc,SSet.ι_chainComplexMap_f]

theorem vanishes {n:ℕ}(u:Simp X n)(h:∀z,u z∈A):point R A u=0:=by
  let t:Simp A n:=⟨fun z=>⟨u z,h z⟩,u.continuous.subtype_mk _⟩
  exact Relative.killed _ _ _ ⟨(TopCat.toSSetObjEquiv _ _).symm t,rfl⟩

theorem check {f g:(chainFunctor R).obj (pair A) ⟶ (chainFunctor R).obj (pair B)}
    (h:∀n (u:Simp X n),point R A u ≫f.f n=point R A u≫g.f n):f=g:=by
  apply HomologicalComplex.hom_ext
  intro n
  refine (cancel_epi (Relative.project (singularPair (pair A)) R n)).mp ?_
  refine SSet.chainComplex_hom_ext fun i=>?_
  exact (Category.assoc _ _ _).symm.trans ((h n ((TopCat.toSSetObjEquiv _ _) i)).trans (Category.assoc _ _ _))

theorem kills (f:pair A⟶pair B)(h:∀x,f.hom.right x∈B):(chainFunctor R).map f=0:=by
  apply check R
  intro n u
  exact (projection R u f).trans ((vanishes R (f.hom.right.hom.comp u) (fun t=>h (u t))).trans Limits.comp_zero.symm)

end d50gen

/-!
## A partition of the identity on the relative complex
-/

section d50part

open scoped Classical Simplicial
open Opposite
open Cycles.Chains (Delta Simp)
variable {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]{A:Set X}{B:Set Y}

variable {ι:Type}[TopologicalSpace ι][DiscreteTopology ι][Fintype ι]
  (R:Type)[CommRing R]

theorem partition (l:C(X,ι))(f:ι→(pair A⟶pair A))
    (h:∀x,(f (l x)).hom.right x=x)(k:∀i x,l x≠i→(f i).hom.right x∈A):
    (∑i,(chainFunctor R).map (f i))=𝟙 _:=by
  apply check R
  intro n u
  let e:=HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  have t:(∑i,(chainFunctor R).map (f i)).f n=∑i,((chainFunctor R).map (f i)).f n:=e.map_sum _ _
  rw [t,Preadditive.comp_sum]
  let a:Delta n:=Classical.arbitrary _
  let j:=l (u a)
  have hu (z):l (u z)=j:=isPreconnected_univ.constant (l.continuous.comp u.continuous).continuousOn
    (mem_univ z) (mem_univ a)
  rw [Finset.sum_eq_single j]
  · have hj:(f j).hom.right.hom.comp u=u:=by
      apply ContinuousMap.ext
      intro y
      rw [←hu y]
      exact h (u y)
    exact (projection R u _).trans ((congrArg (point R A) hj).trans (Category.comp_id _).symm)
  · intro i _ hi
    exact (projection R u _).trans (vanishes _ _ (fun z=>k i (u z) ((hu z).trans_ne hi.symm)))
  simp

abbrev homolog (n:ℕ):=(chainFunctor R).comp
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n)

theorem weights (l:C(X,ι))(f:ι→(pair A⟶pair A))
    (h:∀x,(f (l x)).hom.right x=x)(k:∀i x,l x≠i→(f i).hom.right x∈A)(n:ℕ):
    (∑i,(homolog R n).map (f i))=𝟙 _:=by
  let e:=HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  exact (e.map_sum _ _).symm.trans ((congrArg e.map (partition R l f h k)).trans (e.map_id _))

theorem dies (f:pair A⟶pair B)(h:∀x,f.hom.right x∈B)(n:ℕ):(homolog R n).map f=0:=by
  let e:=HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) n
  exact (congrArg e.map (kills R f h)).trans (e.map_zero _ _)

end d50part

/-!
## Continuous component retractions on a pair
-/

section d50intro

open scoped Classical
variable {X ι:Type}[TopologicalSpace X][TopologicalSpace ι]
  {A:Set X}{Y:ι→Type}[(i:ι)→TopologicalSpace (Y i)]{B:∀i,Set (Y i)}

structure Pieces (A:Set X)(B:∀i,Set (Y i)) where
  tag:C(X,ι)
  incl:∀i,C(Y i,X)
  proj:∀i,C(X,Y i)
  label:∀i y,tag (incl i y)=i
  right:∀x,incl (tag x) (proj (tag x) x)=x
  left:∀i y,proj i (incl i y)=y
  marks:∀i y,incl i y∈A ↔ y∈B i
  off:∀i x,tag x≠i → proj i x∈B i

namespace Pieces
variable (t:Pieces A B)
theorem take (i:ι)(x:X)(h:t.tag x=i):t.incl i (t.proj i x)=x:=h ▸ t.right x
theorem sends (i:ι):MapsTo (t.proj i) A (B i):=by
  intro x hx
  by_cases h:t.tag x=i
  · apply (t.marks _ _).mp
    rw [t.take _ _ h]
    exact hx
  exact t.off _ _ h

def j (i:ι):pair (B i)⟶pair A:=ofMap (t.incl i) (fun x=>(t.marks i x).mpr)
def d (i:ι):pair A⟶pair (B i):=ofMap (t.proj i) (t.sends i)
theorem identity (i:ι):t.j i≫t.d i=𝟙 _:=by
  ext x
  · exact Subtype.ext (t.left i x.val)
  exact t.left i x
theorem other {i j:ι}(h:i≠j)(x:Y i):t.proj j (t.incl i x)∈B j:=t.off j _ ((t.label i x).trans_ne h)

theorem outside {i j:ι}(h:i≠j)(R:Type)[CommRing R](n:ℕ):
    (homolog R n).map (t.j i≫t.d j)=0:=dies R (t.j i≫t.d j) (t.other h) n

theorem splits [DiscreteTopology ι][Fintype ι](R:Type)[CommRing R](n:ℕ):
    (∑i,(homolog R n).map (t.d i≫t.j i))=𝟙 _:=
  weights R t.tag _ t.right (fun i x h=>(t.marks i _).mpr (t.off i x h)) n
end Pieces

end d50intro

end
end SharpPeriods.BoundaryDisjoint
