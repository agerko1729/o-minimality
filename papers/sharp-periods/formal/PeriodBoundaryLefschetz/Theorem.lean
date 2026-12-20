module

public import PeriodBoundaryLefschetz.Comparison

@[expose] public section

/-!
# Simultaneous preservation of finitely many closed subschemes
-/

namespace SharpPeriods.BoundaryLefschetz

open Set Function Cardinal

set_option autoImplicit false

noncomputable section

open scoped Classical TensorProduct
open MarkedScheme (Pt atPt)
open BoundaryAffine (inc T right)
open BoundaryParameter (π reduced)
variable {A R E:Type}[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
  [Algebra A R][IsScalarTower ℂ A R]

open BoundaryAffine.Fiber (Q quot)
variable (A R E)[Algebra A E][IsScalarTower ℂ A E]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][IsAlgClosed E]

def Agrees (X:Finset A)(Y:Finset R)(Z:Finset ℂ)(J:Finset (Ideal R)):Prop:=
    ∃(x:Pt A)(a:ℂ≃+*E)(b:Q R x≃+*reduced A R E),
      (∀c,b (algebraMap ℂ _ c)=algebraMap E _ (a c)) ∧
      (∀c∈Z,a c=algebraMap ℂ E c) ∧ (∀z∈X,a (atPt x z)=algebraMap A E z) ∧
      (∀r∈Y,b (quot R x r)=restrictR A R E r) ∧
      (∀I∈J,(I.map (quot R x).toRingHom).map b.toRingHom=I.map (restrictR A R E))

theorem closed (he:#E = #ℂ)(X:Finset A)(Y:Finset R)(Z:Finset ℂ)(J:Finset (Ideal R)):
    Agrees A R E X Y Z J:=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ R
  choose v hv using fun I:Ideal R=>IsNoetherian.noetherian I
  obtain ⟨x,a,b,hb,hz,hx,hy⟩:=specialize A R E he X (Y∪J.biUnion v) Z
  refine ⟨x,a,b,hb,hz,hx,fun r hr=>hy r (Finset.mem_union_left _ hr),fun I hI=>?_⟩
  have e:Ideal.span (v I:Set R)=I:=hv I
  rw [Ideal.map_map,←e,Ideal.map_span,Ideal.map_span]
  exact congrArg Ideal.span (Set.image_congr (fun z h=>hy z
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨I,hI,h⟩))))

structure Claims:Prop where
  cardinal:∀(C:Type)[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C],
    #(BoundaryGeneric.FieldOf C)=#ℂ
  compare:∀(A R E:Type)[CommRing A][CommRing R][Field E][Algebra ℂ A][Algebra ℂ R][Algebra ℂ E]
    [Algebra A R][IsScalarTower ℂ A R][Algebra A E][IsScalarTower ℂ A E]
    [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][IsAlgClosed E],
    #E = #ℂ → ∀X Y Z J,Agrees A R E X Y Z J

theorem verified:Claims:=⟨@field,@closed⟩

end
end SharpPeriods.BoundaryLefschetz
