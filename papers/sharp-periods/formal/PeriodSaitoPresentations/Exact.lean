module

public import PeriodSaitoPresentations.Families

@[expose] public section

/-!
# Kernels, images and cokernels of genuine rational cohomology arrows
-/

noncomputable section

namespace SharpPeriods.SaitoPresentations

open Set Function AlgebraicGeometry GeometricPeriods DeligneGeometry
open MixedSubobjects (ofMixed)
open DeligneStrata (Structure Variation)
open DeligneSystems (Realized Admissible Identifies index)
open DeligneSubquotient (Has Both)
open DeligneDescentFlags (Maps)
open BoundaryProjection (Map)
open DeligneInjection (Into)
open SaitoExact (RationalMap pull push)
open scoped Schemes Classical
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S}
  {M : Structure P} {N : Structure Q} {B : Structure R} {d l t m : ℕ}


variable (f : Map P Q) (g : Map Q R)
def Exact := ∀x,(f.field x).range=(g.field x).ker

theorem kernel (e : Into f) (r : Rational f) (a : Exact f g) (b : Maps g N B) : ∃M,Embedded f M N :=
  (embedding f e).mpr ⟨r,fun x => (a x).symm ▸ (MixedSubobjects.mixed (b x)).kernel⟩

theorem cokernel (e : g.Onto) (r : Rational g) (a : Exact f g) (b : Maps f M N) : ∃B,Generated g N B :=
  (generation g e).mpr ⟨r,fun x => a x ▸ (MixedSubobjects.mixed (b x)).range⟩

def Through (M : Structure P) (B : Structure R) := ∀x,(M x).Maps (B x) ((g.field x).comp (f.field x))

theorem image (u : f.Onto) (i : Into g) (p : Rational f) (q : Rational g) (s : Through f g M B) :
    ∃! N,Generated f M N ∧ Embedded g N B := by
  choose X h _ using fun x => factor (Q.lattice.full x) (p x) (q x) (u x) (i x) (s x)
  have e := generated f u (fun x => (h x).1)
  exact ⟨X,⟨e,embedded g i (fun x => (h x).2)⟩,fun Y t => e.unique Y t.1.maps⟩

theorem recognizes (p : Generated f M N) (q : Embedded g N B) (U : Structure Q) :
    Maps f M U ↔ Maps g U B :=
  ⟨fun a => (p.unique U a).symm ▸ q.maps,fun a => (q.unique U a).symm ▸ p.maps⟩


end SharpPeriods.SaitoPresentations
