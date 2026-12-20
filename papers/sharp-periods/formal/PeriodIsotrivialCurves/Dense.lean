module

public import PeriodIsotrivialCurves.Ordered

@[expose] public section

/-!
# Admissibility from a product presentation over a dense open set
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open MixedInverseImage (Stable change matching)
variable [Smooth S.hom] (P : Pair S) [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left]
  {M : DeligneStrata.Structure P} (m : System P M)
def Reach (p : L ⟶ S) (x : S.left) := ∃ (T : Space) (_ : Smooth T.hom) (f : T ⟶ S)
  (_ : QuasiCompact f.left) (_ : LocallyOfFiniteType f.left), x∈range f.left ∧ Fixed (pr₂ p f)
def Generic (p : L ⟶ S) := ∃ H : Set S.left, IsOpen H ∧ Dense H ∧ ∀x∈H,Reach p x

theorem Local.generic {p : L ⟶ S} (t : Local p) : Generic p := by
  refine ⟨univ,isOpen_univ,dense_univ,fun x _ => ?_⟩
  obtain ⟨Y,f,_,_,v,u⟩ := t x
  have s : Smooth Y.hom := by rw [←f.w];infer_instance
  exact ⟨Y,s,f,inferInstance,inferInstance,v,u⟩

include m
theorem lifts {x : S.left} (j : Reach P.p x) : SaitoDescent.Above M (start P.degree) (length P.degree) x := by
  obtain ⟨U,_,f,_,_,⟨t,r⟩,d⟩ := j
  obtain ⟨n,y,w⟩ := OrderedMarks.covers (P.i ≫ P.p) x
  let A := OrderedMarks.split (P.i ≫ P.p) n
  let h := pr₁ A.g f
  let g := pr₂ A.g f
  let k := h ≫ A.g
  have e : k=g ≫ f := condition _ _
  have : IsFinite g.left := inferInstanceAs (IsFinite (Limits.pullback.snd A.g.left f.left))
  have : Etale g.left := inferInstanceAs (Etale (Limits.pullback.snd A.g.left f.left))
  have s := smooth g
  have : QuasiCompact k.left := by rw [e];exact inferInstanceAs (QuasiCompact (g.left ≫ f.left))
  have : LocallyOfFiniteType k.left := by rw [e];exact inferInstanceAs (LocallyOfFiniteType (g.left ≫ f.left))
  have := finite P k
  have := compact P k
  have l : Fixed (pr₂ P.p k) := e.symm ▸ Fixed.tower f g d
  let B : Enumeration (pullMap P.p k P.i ≫ pr₂ P.p k) n :=
    (Schemes.pullMap_snd P.p k P.i).symm ▸ labels _ A h
  obtain ⟨c,N,a,b⟩ := model _ B l P.degree
  obtain ⟨z,u,_⟩ := Scheme.Pullback.exists_preimage_pullback y t (w.trans r.symm)
  exact ⟨_,s,_,k,inferInstance,matching P k c,N,⟨z,(congrArg A.g.left u).trans w⟩,
    IntrinsicFibers.compatible P k c m a,b⟩

theorem generic (d : Generic P.p) (s : DeligneSystems.Realized M (start P.degree) (length P.degree)) :
    DeligneSystems.Admissible M (start P.degree) (length P.degree) := by
  obtain ⟨H,u,v,w⟩ := d
  exact SaitoDescent.many M u v (fun x a => lifts P m (w x a)) s


end SharpPeriods.IsotrivialCurves
