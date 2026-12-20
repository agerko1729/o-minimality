module

public import PeriodPureLogOrder.Section

@[expose] public section

/-! # Algebraic logarithmic forms and relative integration -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLogOrder
open PureValuation
open PureResidueLift (Has)
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

variable (v:Character R)
local notation "x₀" => applyAt u v
local notation "z₀" => center A (applyAt u v)

variable {v}(r:Jet v)
local notation "T" => form A h u
local notation "G" => pull A u v

open PurePole (Order)
local notation "L" => locus A h u (v:=v)

open PureThirdKind (Presentation built AlgebraicForm)
open PurePrincipal (Fraction Agrees)
variable [T1Space (Point X)]

open PureThirdKind
variable (E:Presentation X)(M:Finset (Point X))(a:Values X)
variable (s:Fraction E.D.l)(t:Fraction E.D.r)

open PurePunctured
variable {U:Schemes.Space}(D:Compactification U){N:DeligneMarked.Mark U}(m:N.Finite)
  (P:Presentation D.X)(w:PureRelative.V N)(c:Values D.X)

omit [T1Space (Point X)] in
theorem logarithmic {b:Values X}{f:PureCup.Raw (SpaceOf X) 1}(k:PurePole.Weak A b a)
    (z:∀x∉M,a x=0)(i:Integral A M b f):LogForm A M b a:=by
  refine ⟨z,fun x=>?_⟩
  by_cases y:x∈M
  · obtain ⟨g,l,e⟩:=k x
    refine ⟨g,l,?_⟩
    filter_upwards [e] with t t' u'
    have n:t≠center A x:=by intro q;rw [q,pivot] at u';exact u' y
    rw [t' n,div_eq_mul_inv]
  obtain ⟨g,l,e⟩:=i x y
  rw [z x y]
  exact local_simple i (local_zero e.self_of_nhds.1 l) fun _=>rfl

def Integrals := (∀x∉D.Z,c x=0) ∧ ∃s t,Section P c s t ∧∃b,
  built D.atlas D.algebraic s b ∧ built D.atlas D.algebraic t b ∧
    ∃f:PureCup.Raw (SpaceOf D.X) 1,PureRelative.Reads (M:=D.Z) N D.points f w ∧ Integral D.atlas D.Z b f

attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve

theorem representation: Integrals D P w c ↔ D.Represents P w c:=by
  have:T1Space (Point D.X):=inferInstanceAs (T1Space (SpaceOf D.X))
  constructor
  · rintro ⟨z,s,t,l,b,i,j,f,k,g⟩
    exact ⟨b,⟨s,t,l.1,i,j⟩,logarithmic _ _ _ (parts _ _ P c s t l i j) z g,f,k,g⟩
  rintro ⟨b,⟨s,t,k,i,j⟩,q,l⟩
  exact ⟨q.1,s,t,⟨k,residues _ _ _ s P.first q i,residues _ _ _ t P.second q j⟩,b,i,j,l⟩

theorem periods: Integrals D P w c ↔ w∈(D.degreeOne m).F 1 ∧ c=D.residue w :=
  (representation D P w c).trans (D.periods m P w c)

end SharpPeriods.PureLogOrder
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureLogOrder
open PureValuation
open PureResidueLift (Has)
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

variable (v:Character R)
local notation "x₀" => applyAt u v
local notation "z₀" => center A (applyAt u v)

variable {v}(r:Jet v)
local notation "T" => form A h u
local notation "G" => pull A u v

open PurePole (Order)
local notation "L" => locus A h u (v:=v)

open PureThirdKind (Presentation built AlgebraicForm)
open PurePrincipal (Fraction Agrees)
variable [T1Space (Point X)]

open PureThirdKind
variable (E:Presentation X)(M:Finset (Point X))(a:Values X)
variable (s:Fraction E.D.l)(t:Fraction E.D.r)

open PurePunctured
variable {U:Schemes.Space}(D:Compactification U){N:DeligneMarked.Mark U}(m:N.Finite)
  (P:Presentation D.X)(w:PureRelative.V N)(c:Values D.X)

attribute [local instance] PureIntrinsic.proper
omit [T1Space (Point X)] in
theorem prescribe [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom](p:∀x∉M,a x=0):
    (∃s t,Section E a s t) ↔ ∑x∈M,a x=0:=by
  have:=PureCharts.hausdorff (PureIntrinsic.map X)
  obtain ⟨_,⟨A,h⟩,z⟩:=PureThirdKind.scheme X
  exact (sections A h E M a p).trans ((z A h E M).2.1 a p)

structure Claims :Prop where
  localOrder :∀{X:Schemes.Space}{R:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R⟶X)[IsOpenImmersion u.left]
    (v:Character R)(r:Jet v)(η:F R)(q:R)(n:ℕ)(c:ℂ),
    Order (PureValuation.pull A u v q) (center A (applyAt u v)) n→
      (Local r η q c ↔Has A (fraction A h u η q) (applyAt u v) c)
  globalOrder :∀{X:Schemes.Space}[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom](E:Presentation X)(M:Finset (Point X))(a:Values X),
    (∀x∉M,a x=0)→((∃s t,Section E a s t) ↔ ∑x∈M,a x=0)
  relative :∀{U:Schemes.Space}(D:Compactification U){N:DeligneMarked.Mark U}(m:N.Finite)
    (P:Presentation D.X)(w:PureRelative.V N)(c:Values D.X),
    Integrals D P w c ↔ w∈(D.degreeOne m).F 1 ∧ c=D.residue w

theorem verified :Claims where
  localOrder A h u _ _ r _ _ _ c t:=local_iff A h u r c t
  globalOrder E M a p:=prescribe E M a p
  relative:=@periods

end SharpPeriods.PureLogOrder
