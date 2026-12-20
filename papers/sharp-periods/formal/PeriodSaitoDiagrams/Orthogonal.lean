module

public import PeriodSaitoDiagrams.Descent

@[expose] public section

/-!
# The orthogonal lift on the jointly generated weight quotients
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))


variable {f g} (a : Lifts f N M) (b : Tests g M H)
  (u : ∀i,Ordinary (N i)) (w : ∀j,Ordinary (H j))

namespace Lifts
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)
open MixedProducts (mixed combine layers)

open SaitoPolarizations (fiber Forms act project pairing)
open DeligneGradedMap (pr)
variable (v : Ordinary M) {k : ℕ} (A : ∀i,Column (N i) (k-1) k k)
local notation "j₀" => (k:ℤ)-1

abbrev arrow (i : ι) := project (f i) (a.maps i) j₀ k
abbrev toGrade (x : Point S) := combine (fun i => a.arrow (k:=k) i x)
abbrev grade (x : Point S) := MixedProducts.sumGrade (fun i => A i x)

theorem onto (x : Point S) : Surjective (a.toGrade (k:=k) x) := by
  intro y
  obtain ⟨z,rfl⟩ := (RationalHodge.low _ _).mkQ_surjective y
  have r := (congrFun (a.induced x).1 (k:ℤ)).le z.prop
  obtain ⟨t,ht,e⟩ := r
  let w (i) : (N i x).W k := ⟨t i,ht i⟩
  let d (i) := DeligneGradedMap.step (a.maps i x) k (w i)
  have b : ∑i,d i=z := by
    apply Subtype.ext
    change ((M x).W k).subtype (∑i,d i)=z.val
    rw [map_sum]
    exact e
  refine ⟨fun i => pr (N i x) j₀ k (w i),?_⟩
  change ∑i,pr (M x) j₀ k (d i)=pr (M x) j₀ k z
  rw [←map_sum,b]

theorem fits (x : Point S) : DeligneOrthocomplement.Map (a.toGrade x) (grade A x) ((M x).gr_full k) ((M x).grF k) :=
  ⟨((M x).pure k).opposed false,MixedProducts.to_rat _ ((M x).gr_full k) (fun i => DeligneGradedMap.rational (a.maps i x) _ _),
    fun p _ t => ((M x).grF k p).sum_mem (fun i _ => DeligneGradedMap.hodge (a.maps i x) _ _ _ (t i))⟩

abbrev lift (x : Point S) := (a.fits A x).lift (a.onto x)
def form : Forms M j₀ k := fun x => LinearMap.BilinForm.comp (grade A x).H.B (a.lift A x) (a.lift A x)

include v in
theorem positive : SaitoPolarizations.Scaled (a.form A) k := by
  intro x
  obtain ⟨C,r,t,_,_,w⟩ := (a.fits A x).polarized (a.onto x)
  refine ⟨DeligneLayers.layer C (DeligneLayers.vanishes (M x) (v.effective x) k),r,by exact_mod_cast t,
    LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
  change C.H.B y z=(r:ℂ)*a.form A x y z
  erw [w,nsmul_eq_mul]
  rfl
end Lifts


end SharpPeriods.SaitoDiagrams
