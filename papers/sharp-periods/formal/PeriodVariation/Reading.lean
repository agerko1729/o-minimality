module

public import PeriodVariation.Sheet
public import PeriodVariation.Product
public import PeriodConnecting.Absolute
public import PeriodBaseChange.Density

@[expose] public section

/-! # Evaluation of the added variables by smooth coefficient functions -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type}
    (w : E.base.Ambient → κ → ℂ) (i : (shape m).Node)

abbrev varied (A : Covering m K) (κ : Type) := extended (absolute A) κ

def point (x : (E.space i).Ambient) (hx : x ∈ locus E U i) : (varied A κ).ring i →+* ℂ :=
  ((E.space i).point hx.1).toRingHom.comp (valueAt (absolute A) (w (param E i x)) i).toRingHom

theorem point_C {x : (E.space i).Ambient} (hx : x ∈ locus E U i) (b : (absolute A).ring i) :
    point E U w i x hx (MvPolynomial.C b) = (E.space i).value b x := by
  change (E.space i).point hx.1 (valueAt (absolute A) _ _ (MvPolynomial.C b)) = _
  rw [at_C]
  exact (E.space i).point_value _ _

theorem point_scalar {x : (E.space i).Ambient} (hx : x ∈ locus E U i) (b : ℂ) :
    point E U w i x hx (algebraMap ℂ ((varied A κ).ring i) b) = b := by
  change (E.space i).point hx.1 (valueAt (absolute A) _ _ (algebraMap ℂ _ b)) = _
  rw [AlgHom.commutes]
  change (E.space i).point hx.1 (algebraMap K (A.ring i) (algebraMap ℂ K b)) = b
  rw [← IsScalarTower.algebraMap_apply ℂ K,AlgHom.commutes]
  rfl

theorem point_X {x : (E.space i).Ambient} (hx : x ∈ locus E U i) (j : κ) :
    point E U w i x hx (MvPolynomial.X j) = w (param E i x) j := by
  rw [← point_scalar E U w i hx (w (param E i x) j)]
  unfold point
  exact congrArg ((E.space i).point hx.1)
    ((at_X (absolute A) (w (param E i x)) i j).trans ((valueAt (absolute A) (w (param E i x)) i).commutes _).symm)

def value (b : (varied A κ).ring i) (z : RealSpace (E.base.dim+(E.space i).dim)) :=
  if h : suffix z ∈ locus E U i then point E U w i _ h b else 0

theorem at_point {x : (E.space i).Ambient} (hx : x ∈ locus E U i) (s : E.base.Ambient) (b : (varied A κ).ring i) :
    slice (value E U w i) s b x = point E U w i x hx b := by
  simp only [Hartshorne.slice,value,suffix_append,dite_eq_left hx]

def Smooth := ∀ x ∈ U, ∀ j, ContDiffAt ℝ 2 (fun y => w y j) x

variable (hw : Smooth E U w) (s : E.base.Ambient) {x : (E.space i).Ambient} (hx : x ∈ locus E U i)

include hw hx in
theorem smooth (b : (varied A κ).ring i) : SmoothValue (locus E U i) (slice (value E U w i) s b) x := by
  have he (j) : ContDiffAt ℝ 2 (fun z => w (param E i z) j) x :=
    (hw _ hx.2 j).comp x (E.base.pre_smooth _ _).contDiffAt
  induction b using MvPolynomial.induction_on with
  | C a =>
    refine ⟨(E.space i).value a,((E.space i).polynomial a).smooth.contDiffAt,Eventually.of_forall fun y hy => ?_⟩
    rw [at_point _ _ _ _ hy,point_C]
  | add a b ha hb =>
    obtain ⟨g,hg,hg'⟩ := ha
    obtain ⟨f,hf,hf'⟩ := hb
    refine ⟨_,hg.add hf,?_⟩
    filter_upwards [hg',hf'] with y h₁ h₂ hy
    rw [h₁ hy,h₂ hy]
    simp only [at_point _ _ _ _ hy,map_add]
  | mul_X a j ha =>
    obtain ⟨g,hg,hg'⟩ := ha
    refine ⟨_,hg.mul (he j),?_⟩
    filter_upwards [hg'] with y h₁ hy
    rw [h₁ hy]
    simp only [at_point _ _ _ _ hy,map_mul]
    exact congrArg _ (point_X E U w i hy j).symm

end SharpPeriods.Variation.Sheet


end

/-! # Realization of weighted absolute cochains on the preimage of a slice -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Sheet

local instance (priority := high) {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)
    (i : Cech.Index m) : Algebra ℂ ((absolute A).ring i) := (absolute A).alg i

variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (U : Set E.base.Ambient) {κ : Type}
    (w : E.base.Ambient → κ → ℂ) (hw : Smooth E U w)
    (i j : (shape m).Node) (s : E.base.Ambient)

def reads : Reads ℂ ((varied A κ).ring i) (range ((coords E U).place s i)) (slice (value E U w i) s) := by
  rw [range_place]
  exact {
    point := point E U w i
    agrees := fun _ h b => (at_point E U w i h s b).symm
    base := fun _ h _ e b => by rw [at_point _ _ _ _ h,at_point _ _ _ _ e,point_scalar,point_scalar]
    smooth := fun _ h b => smooth E U w i hw s h b }

theorem point_arrow (h : Le (m:=m) i j) {x : (E.space j).Ambient} (hx : x ∈ locus E U j)
    {y : (E.space i).Ambient} (hy : y ∈ locus E U i) (he : y = E.pre i j (A.restrict i j h) x)
    (b : (varied A κ).ring i) :
    point E U w i y hy b = point E U w j x hx ((varied A κ).restrict i j h b) := by
  have hp : param E i y = param E j x := he ▸ (E.lands _ (A.along i j h) (at_param E U j hx)).2
  have hb (b : A.ring i) : (E.space i).value b y = (E.space j).value (A.restrict i j h b) x := by
    rw [he]
    exact (E.space i).pre_value _ _ b hx.1
  change point E U w i y hy b = point E U w j x hx (transition (absolute A) κ i j h b)
  induction b using MvPolynomial.induction_on with
  | C b => rw [transition_C,point_C,point_C];exact hb b
  | add a b ha hb => simp only [map_add,ha,hb]
  | mul_X a l ha =>
    simp only [map_mul,transition_X,ha]
    exact congrArg _ ((point_X E U w i hy l).trans
      ((congrArg (fun u => w u l) hp).trans (point_X E U w j hx l).symm))

def realization : Realization (coords E U) (varied A κ).cochains univ where
  value := value E U w
  reads s _ i := reads E U w hw i s
  zero s _ i b hb x := by
    refine (at_point E U w i x.2 s b).trans ?_
    have he := (specialize (absolute A) (w (param E i x.val))).along i hb
    exact ((E.space i).point_value x.2.1 _).trans ((E.space i).vanishes x.2.1 he)
  weight s _ i j e x := by
    refine (at_point E U w j x.2 s _).trans ?_
    exact point_scalar E U w j x.2 _
  arrows s _ i j e b x := by
    refine (at_point E U w i ((bundle E U).map i j e s x).2 s b).trans
      (Eq.trans ?_ (at_point E U w j x.2 s _).symm)
    exact point_arrow E U w i j (adj e).subset x.2 _ rfl b

def atFiber : RelativeBase.Arrow (ground K) (varied A κ) A :=
  RelativeBase.Arrow.up (ground K) (specialize (absolute A) (w s))

theorem compatible (hs : s ∈ U) :
    RelativeBase.Compatible (atFiber E w s) (realization E U w hw) (E.realize A.constant) (enter E U hs) := by
  refine ⟨fun i b x => ?_,fun _ _ _ h => h⟩
  change slice (value E U w i) 0 b x.val = slice (E.value i) s _ x.val
  rw [at_point E U w i (inside E U i hs x.2)]
  refine Eq.trans ?_ (Layout.value_at E i _ s _).symm
  have hp : param E i x.val = s := x.2.2
  unfold point
  rw [hp]
  exact (E.space i).point_value x.2.1 _

end SharpPeriods.Variation.Sheet
