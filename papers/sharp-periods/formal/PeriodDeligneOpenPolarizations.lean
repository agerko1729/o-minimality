module

public import PeriodDeligneOpenGenerators

@[expose] public section

/-! # Pathwise transport of a polarization without a cohomological degree cutoff -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenPolarizations
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point)
open MixedComparison (V)
open DeligneStrata (Structure Variation)
open DeligneSystems (space lattice lo hi At Layers Span Realized Admissible depth)
open DeligneLayers (Layer projection filtration)
open scoped Classical Schemes Topology ComplexOrder
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : SaitoPolarizations.Ordinary M)
  {d l : ℕ} (j : Fin l) {x y z : Point S}



open ConstantGrades (F π Loops Paths)
abbrev act (v:SaitoPolarizations.Ordinary M) (γ:Path x y) (j:Fin l):space M d x j ≃ₗ[ℂ]space M d y j :=
    SaitoPolarizations.turn (d:=d) v j γ
abbrev high (γ:Path x y) := RationalHodge.restrict (DeligneSystems.travel γ)
    (SaitoPolarizations.moves v γ (DeligneSystems.slot d l j.succ))
theorem apply (γ : Path x y) (a : hi M d l x j) :
    act v γ j (π M d j x a)=π M d j y (high (d:=d) v j γ a) := rfl

theorem onto : Surjective (π M d j x) := Submodule.mkQ_surjective _

theorem join (γ : Path x y) (δ : Path y z) :
    act (d:=d) v (γ.trans δ) j=(act v γ j).trans (act v δ j) := by
  apply LinearEquiv.ext
  intro b
  obtain ⟨a,rfl⟩ := onto j b
  rw [LinearEquiv.trans_apply,apply,apply,apply]
  exact congrArg (π M d j z) (Subtype.ext (DFunLike.congr_fun (FiniteHodge.join P γ δ) a.val))

theorem undo (γ : Path x y) (a : space M d x j) : act v γ.symm j (act v γ j a)=a := by
  obtain ⟨b,rfl⟩ := onto j a
  rw [apply,apply]
  exact congrArg (π M d j x) (Subtype.ext (FiniteHodge.undo P γ b.val))

def Trivial (d : ℕ) := ∀ (x : Point S) (γ : Path x x) (a : space M d x j),act v γ j a=a
def Filtered (d : ℕ) := ∀ (x y : Point S) (γ : Path x y) p,(F M d j x p).map (act v γ j).toLinearMap≤F M d j y p

theorem same (u : Trivial v j d) (γ δ : Path x y) : act (d:=d) v γ j=act v δ j := by
  apply LinearEquiv.ext
  intro a
  apply (act (d:=d) v δ.symm j).injective
  rw [undo,←LinearEquiv.trans_apply,←join,u]

theorem match_step (t : Filtered v j d) (γ : Path x y) (p : ℤ) :
    (F M d j x p).map (act v γ j).toLinearMap=F M d j y p := by
  refine le_antisymm (t _ _ γ p) ?_
  intro a h
  obtain ⟨b,rfl⟩ := (act v γ j).surjective a
  have e := t _ _ γ.symm p ⟨_,h,rfl⟩
  change act v γ.symm j (act v γ j b)∈F M d j x p at e
  rw [undo] at e
  exact ⟨b,e,rfl⟩


end SharpPeriods.DeligneOpenPolarizations


end

/-! ## Integral polarizations on constant graded pieces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenPolarizations
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point)
open MixedComparison (V)
open DeligneStrata (Structure Variation)
open DeligneSystems (space lattice lo hi At Layers Span Realized Admissible depth)
open DeligneLayers (Layer projection filtration)
open scoped Classical Schemes Topology ComplexOrder
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : SaitoPolarizations.Ordinary M)
  {d l : ℕ} (j : Fin l) {x y z : Point S}



open ConstantGrades (F π Loops Paths)
open FiniteHodge (center reaches centers)
variable (u : Trivial v j d) (t : Filtered v j d) (B : ∀ x,At M d l x j)

def push (γ : Path x y) : At M d l y j := by
  let A := PureTransfer.push (B x).full (B y).full (act v γ j) (fun z => (SaitoPolarizations.integral v γ (a:=DeligneSystems.slot d l j.castSucc) (b:=DeligneSystems.slot d l j.succ) z).symm)
    (B x).polarization
  exact ⟨(B y).full,A.H,A.real,A.integral,fun p => (match_step v j t γ p).symm.trans (A.steps p)⟩

theorem pushes (γ : Path x y) (a b : space M d x j) :
    (push v j t B γ).H.B (act v γ j a) (act v γ j b)=(B x).H.B a b :=
  PureTransfer.form_eval _ (act v γ j) (B x).polarization a b

def layer (x : Point S) : At M d l x j := push v j t B (reaches x).symm.somePath

include u
theorem initial (g : x=center y) (γ : Path x y) (a b : space M d x j) :
    (layer v j t B y).H.B (act v γ j a) (act v γ j b)=(B x).H.B a b := by
  subst x
  rw [same v j u γ (reaches y).symm.somePath]
  exact pushes v j t B _ a b

theorem preserves (γ : Path x y) (a b : space M d x j) :
    (layer v j t B y).H.B (act v γ j a) (act v γ j b)=(layer v j t B x).H.B a b := by
  let c := (reaches x).symm.somePath
  obtain ⟨a,rfl⟩ := (act v c j).surjective a
  obtain ⟨b,rfl⟩ := (act v c j).surjective b
  have p := initial v j u t B (centers γ) (c.trans γ) a b
  rw [join,LinearEquiv.trans_apply,LinearEquiv.trans_apply] at p
  exact p.trans (initial v j u t B rfl c a b).symm


end SharpPeriods.DeligneOpenPolarizations


end

/-! ## All weights of a mixed system including the open part -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenPolarizations
open Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point)
open MixedComparison (V)
open DeligneStrata (Structure Variation)
open DeligneSystems (space lattice lo hi At Layers Span Realized Admissible depth)
open DeligneLayers (Layer projection filtration)
open scoped Classical Schemes Topology ComplexOrder
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : SaitoPolarizations.Ordinary M)
  {d l : ℕ} (j : Fin l) {x y z : Point S}



open ConstantGrades (F π Loops Paths)
open DeligneSystems (travel)
theorem trivial (k : Loops M d j) : Trivial v j d := by
  intro x γ a
  obtain ⟨b,rfl⟩ := onto j a
  rw [apply]
  exact (Submodule.Quotient.eq _).mpr (k _ γ b.val b.prop)

theorem filtered (k : Paths M d j) : Filtered v j d := by
  rintro x y γ p _ ⟨_,⟨b,h,rfl⟩,rfl⟩
  obtain ⟨a,⟨s,m⟩,r,g,q⟩ := Submodule.mem_sup.mp (k _ _ γ p b.val h b.prop)
  let w : hi M d l y j := ⟨a,m⟩
  have n : π M d j y (high v j γ b)=π M d j y w := by
    apply (Submodule.Quotient.eq _).mpr
    change travel γ b.val-a∈lo M d l y j
    rwa [←q,add_sub_cancel_left]
  exact ⟨w,s,((apply v j γ b).trans n).symm⟩

theorem realize (s : Span M d l) (C : Layers M d l) (a : ∀ j : Fin l,Trivial v j d)
    (b : ∀ j : Fin l,Filtered v j d) : Realized M d l := by
  let L : Layers M d l := fun x j => layer v j (b j) (fun y => C y j) x
  have p : SaitoPolarizations.Invariant v L := fun j _ _ γ => preserves v j (a j) (b j) _ γ
  exact SaitoPolarizations.realizes v s L (SaitoPolarizations.flat v L p)

def Claims := ∀ {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P}, SaitoPolarizations.Ordinary M →
  ∀ {d l : ℕ},Span M d l → Nonempty (Layers M d l) → (∀ j : Fin l,Loops M d j ∧ Paths M d j) → Realized M d l

theorem verified : Claims :=
  fun v _ _ h C w => realize v h C.some (fun j => trivial v j (w j).1) (fun j => filtered v j (w j).2)


end SharpPeriods.DeligneOpenPolarizations
