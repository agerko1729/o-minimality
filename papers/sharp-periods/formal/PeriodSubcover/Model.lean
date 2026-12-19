module

public import PeriodSubcover.Corners
public import PeriodSubcover.Quotient

@[expose] public section

/-! # A smooth diagram realizing an augmented principal cover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} (K : Type) [CommRing K] {R : Type} [CommRing R] [Algebra K R]
    {V : Finset (Vertex l)} (p : ↥V → R) (I : Ideal R)

abbrev denom (i : Index l) := Koszul.prodAt p (key V i)
abbrev ring (i : Index l) := Loc (denom p i)
abbrev algebra (i : Index l) := put K (denom p i)

theorem divides {i j : Index l} (h : Le i j) : denom p i ∣ denom p j := Koszul.prod_sub p (key_mono V h)

abbrev diagram : Covering l K where
  ring := ring p
  ideal i := I.map (algebra K p i)
  restrict _ _ h := enlarge K (divides p h)
  comp _ _ _ h g := enlarge_chain K (divides p h) (divides p g)
  id _ := enlarge_id K
  along _ _ h := enlarge_along K (divides p h) I

instance [Algebra.FiniteType K R] : ∀ i, Algebra.FiniteType K ((diagram K p I).ring i) :=
  fun i => loc_finite (denom p i)

instance [Algebra.FormallySmooth K R] : ∀ i, Algebra.FormallySmooth K ((diagram K p I).ring i) :=
  fun i => loc_smooth (denom p i)

instance [Algebra ℂ R] : ∀ i, Algebra ℂ ((diagram K p I).ring i) :=
  fun i => inferInstanceAs <| Algebra ℂ (Loc (denom p i))

instance [Algebra ℂ K] [Algebra ℂ R] [IsScalarTower ℂ K R] :
    ∀ i, IsScalarTower ℂ K ((diagram K p I).ring i) :=
  fun i => inferInstanceAs <| IsScalarTower ℂ K (Loc (denom p i))

variable (r : Index l) (h : Disjoint (setAt r) V) (hc : Ideal.span (range p) ⊔ I = ⊤)

def affine : Coordinates (diagram K p I) V r R where
  I := I
  p := p
  cover := hc
  map S := algebra K p (node V r S)
  comm S T e := enlarge_comp K (divides p (node_mono V r e))
  localize S := by
    have he : Koszul.prodAt p S = denom p (node V r S) := (congrArg _ (key_node h S)).symm
    rw [he]
    exact ⟨put_local _,rfl⟩

include h hc in
theorem affine_corner [Algebra ℂ K] : Corner (diagram K p I) V r := coordinates (affine K p I r h hc) h

end SharpPeriods.Subcover


end

/-! # Presenting a singular corner by a smooth localization diagram -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K R T : Type} [CommRing K] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {A : Covering l K} {V : Finset (Vertex l)} {r : Index l} (P : Coordinates A V r R)
    (q : T →ₐ[K] R) (hq : Surjective q)

def liftGen (i : ↥V) := (hq (P.p i)).choose

theorem liftGen_eq (i : ↥V) : q (liftGen P q hq i) = P.p i := (hq (P.p i)).choose_spec

theorem liftGen_prod (S : Keys V) : q (Koszul.prodAt (liftGen P q hq) S) = Koszul.prodAt P.p S := by
  simp only [Koszul.prodAt,map_prod,liftGen_eq]

abbrev model := diagram K (liftGen P q hq) (P.I.comap q)

theorem descends (i : Index l) :
    Localization.Sections (P.map (key V i)) (Submonoid.powers (q (denom (liftGen P q hq) i))) P.I
      (A.ideal (node V r (key V i))) := by
  rw [denom,liftGen_prod]
  exact P.localize _

def project (i : Index l) : (model P q hq).ring i →ₐ[K] A.ring (node V r (key V i)) :=
  extend q _ (descends P q hq i)

theorem project_comp (i : Index l) : (project P q hq i).comp (algebra K (liftGen P q hq) i) =
    (P.map (key V i)).comp q := extend_comp q _ _

theorem project_ideal (i : Index l) : (model P q hq).ideal i = (((retract V r).pull A).ideal i).comap (project P q hq i) :=
  extend_ideal q _ (descends P q hq i)

def toModel : Hom (model P q hq) ((retract V r).pull A) where
  map := project P q hq
  along i := (project_ideal P q hq i).le
  comm i j h := by
    let p := liftGen P q hq
    let u := A.restrict _ _ (node_mono V r (key_mono V h))
    apply local_ext (denom p i)
    change (u.comp (project P q hq i)).comp (algebra K p i) =
      ((project P q hq j).comp (enlarge K (divides p h))).comp (algebra K p i)
    dsimp only [p]
    rw [AlgHom.comp_assoc,AlgHom.comp_assoc,show (enlarge K (divides p h)).comp (algebra K p i) = algebra K p j from enlarge_comp ..,
      project_comp,project_comp,← AlgHom.comp_assoc,
      show u.comp (P.map (key V i)) = P.map (key V j) from P.comm _ _ (key_mono V h)]

theorem closed_model : (toModel P q hq).Closed :=
  fun i => ⟨extend_onto q _ (descends P q hq i) hq,project_ideal P q hq i⟩

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (A.ring i)] (Q : Generators A)
    (h : Disjoint (setAt r) V)

include P q hq h in
theorem acyclic_model [Algebra.FiniteType K T] [Algebra ℂ T] [IsScalarTower ℂ K T] [Algebra.FormallySmooth K T] :
    Corner Q.ambient V r := by
  apply (local_model Q (toModel P q hq) (closed_model P q hq)).mpr
  exact affine_corner K _ _ r h (lift_cover q hq _ _ (liftGen_eq P q hq) P.I P.cover)

include P h in
theorem singular_corner [Algebra.FiniteType K R] : Corner Q.ambient V r := by
  obtain ⟨s,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (inferInstance : Algebra.FiniteType K R)
  exact acyclic_model P g hg Q h

end SharpPeriods.Subcover


end

/-! # Intrinsic restriction on a subcover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Subcover

variable {l m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K) (f : Fin m → Fin l)
    [∀ i, Algebra.FiniteType K (A.ring i)] (Q : Generators A)

abbrev restrict (k : ℕ) := intrinsic f (Hom.id (shift A f)) k

theorem via_kernel (hf : Injective f) (ha : Acyclic Q.ambient (deleted f)) (k : ℕ) :
    Bijective (restrict A f k) := by
  let u := Hom.id (shift Q.ambient f)
  let b := Hom.id (shift A f)
  have he : ((shiftMap f Q.π).comp u).Agrees (b.comp (shiftMap f Q.π)) := Hom.self _
  refine intrinsic_bijective f b Q.π Q.closed (shiftMap f Q.π) (shift_closed f _ Q.closed) u he ?_
  rw [Refinement.pull,show u = Hom.id _ from rfl,Hom.id_induced,LinearMap.id_comp]
  exact Leray.restriction _ _ hf ha k

theorem via_corners (hf : Injective f) (ha : Corners Q.ambient (kept f) (deleted f)) (k : ℕ) :
    Bijective (restrict A f k) :=
  via_kernel A f Q hf (ha.acyclic (upper f) (splits f)) k

theorem principal (hf : Injective f) (h : PrincipalCorners A (kept f) (deleted f)) (k : ℕ) :
    Bijective (restrict A f k) :=
  via_corners A f (generators A) hf (fun i hi hd => singular_corner (h i hi hd).some.coords _ hd) k

def equiv (hf : Injective f) (h : PrincipalCorners A (kept f) (deleted f)) (k : ℕ) :
    Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology (shift A f) k :=
  LinearEquiv.ofBijective (restrict A f k) (principal A f hf h k)

end SharpPeriods.Subcover
