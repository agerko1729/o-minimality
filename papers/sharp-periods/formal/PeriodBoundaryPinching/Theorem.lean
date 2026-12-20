module

public import PeriodBoundaryPinching.Excision

@[expose] public section

/-!
# The pinching theorem for relative singular cohomology in families
-/

namespace SharpPeriods.BoundaryPinching

open Set Function Filter Topology CategoryTheory RelativeBetti Cycles.Transport

set_option autoImplicit false

noncomputable section

/-!
## An explicit integral comparison with the stable relative system
-/

section d32betti

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

variable {m n:ℕ}{F:MarkedMotion.Family S n m}{B:Family S X}
namespace Labeled
variable (q:Labeled F B)

variable (k:ℕ)
def homology (x:S) : F.space.hom k x≃ₗ[ℂ]q.markedPair.hom k x :=
  LinearEquiv.ofBijective (q.normalize.push k x)
    ((ConcreteCategory.isIso_iff_bijective _).mp (DeligneExcision.complex_iso _ k (q.integral x k)))
def cycle (x:S) := (q.homology k x).symm.toLinearMap.comp (q.addMarks.push k x)
abbrev field (x:S) : F.space.V k x→ₗ[ℂ]B.V k x := (q.cycle k x).dualMap
abbrev compare (x:S) := DeligneExcision.dual (q.normalize.pair x) k (q.integral x k)
theorem factor (x:S)(a:F.space.V k x) :
    q.field k x a=RelativeBetti.pull k (q.addMarks.pair x) ((q.compare k x).symm a) := rfl
theorem projects (x:S)(a:q.markedPair.V k x) :
    q.field k x (q.compare k x a)=RelativeBetti.pull k (q.addMarks.pair x) a := by
  rw [factor,LinearEquiv.symm_apply_apply]
theorem maps (x:S) : MapsTo (q.field k x) (lattice (F.space.pair x) k) (lattice (B.pair x) k) := by
  intro v hv
  obtain ⟨a,rfl⟩:=(q.compare k x).surjective v
  rw [q.projects]
  exact integral_pull k _ ((DeligneExcision.exact_lattice _ _ (q.integral x k) a).mp hv)
theorem movement {s t:S}(γ:Path s t){v:B.hom k s}{w:B.hom k t}(h:B.Travels k γ v w) :
    F.space.Travels k γ (q.cycle k s v) (q.cycle k t w) := by
  obtain ⟨b,hb,_⟩:=Local.travels F.space k γ F.stable (q.cycle k s v)
  have a:=q.addMarks.travels γ k h
  have c:=q.normalize.travels γ k hb
  change q.markedPair.Travels k γ ((q.homology k s) ((q.homology k s).symm _)) (q.homology k t b) at c
  rw [LinearEquiv.apply_symm_apply] at c
  have e:= (Local.travels q.markedPair k γ q.augment.stable _).unique c a
  have hy:b=q.cycle k t w := (q.homology k t).eq_symm_apply.mpr e
  exact hy ▸ hb

theorem surjective (x:S) : Surjective (q.field 1 x) := by
  intro v
  obtain ⟨a,ha⟩:=q.onto_pull x v
  exact ⟨q.compare 1 x a,(q.projects 1 x a).trans ha⟩

theorem kernel (x:S) : (q.field 1 x).ker≤DeligneLineHodge.W₀ (F.distinct x) := by
  intro u hu
  obtain ⟨a,rfl⟩:=(q.compare 1 x).surjective u
  change q.field 1 x (q.compare 1 x a)=0 at hu
  rw [q.projects,q.add_eq] at hu
  have e:RelativeBetti.pull 1 (DeligneFiniteMarks.arrow (q.inside x)) a=0 := by
    apply (backward 1 (B.iso x)).injective
    rw [map_zero]
    exact (BettiModel.compound (B.iso x).hom (DeligneFiniteMarks.arrow (q.inside x)) 1 a).symm.trans hu
  apply (DeligneLineHodge.loops (F.distinct x) _).mpr
  intro p hp
  let α:=q.normalize.pair x
  let β:=DeligneFiniteMarks.arrow (q.inside x)
  let r : PathCocycles.Arc (B.bundle.space x) := PathHomology.image α p
  have hr:r 1=r 0:=congrArg α.hom.right hp
  let v:=PathHomology.path (B.bundle.fiber x) ℂ r (Or.inl hr)
  have h₁:=PathHomology.map_path ℂ α p (Or.inl hp)
  have h₂:=PathHomology.map_path ℂ β r (Or.inl hr)
  change a (PathHomology.push ℂ α _)=0
  refine (congrArg a h₁).trans ((congrArg a h₂).symm.trans ?_)
  change RelativeBetti.pull 1 β a v=0
  rw [e];rfl
end Labeled

end d32betti

/-!
## The pinching theorem for relative singular cohomology in families
-/

section d32cert

open scoped Classical
variable {S X Y Z:Type} [TopologicalSpace S][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

variable {m n:ℕ}{F:MarkedMotion.Family S n m}{B:Family S X}

structure Result (q:Labeled F B) : Prop where
  original : B.Trivializes ∧ Local.Stable B
  enlarged : q.markedPair.Trivializes ∧ Local.Stable q.markedPair
  normalization : ∀x k,IsIso ((RelativeBetti.integral k).map (q.normalize.pair x))
  factor : ∀k x a,q.field k x (q.compare k x a)=RelativeBetti.pull k (q.addMarks.pair x) a
  integral : ∀k x,MapsTo (q.field k x) (lattice (F.space.pair x) k) (lattice (B.pair x) k)
  transport : ∀(k:ℕ){s t:S}(γ:Path s t){v:B.hom k s}{w:B.hom k t},B.Travels k γ v w →
    F.space.Travels k γ (q.cycle k s v) (q.cycle k t w)
  quotient : ∀x,Surjective (q.field 1 x) ∧ (q.field 1 x).ker≤DeligneLineHodge.W₀ (F.distinct x)

theorem result (q:Labeled F B) : Result q :=
  ⟨⟨q.trivializes,q.stable⟩,⟨q.augment.trivializes,q.augment.stable⟩,q.integral,q.projects,q.maps,q.movement,
    fun x=>⟨q.surjective x,q.kernel x⟩⟩

def Claims : Prop := ∀(S X:Type)[TopologicalSpace S][TopologicalSpace X],
    ∀(n m:ℕ)(F:MarkedMotion.Family S n m)(B:Family S X)(q:Labeled F B),Result q

theorem verified : Claims := fun _ _ _ _ _ _ _ _=>result

end d32cert

end
end SharpPeriods.BoundaryPinching
