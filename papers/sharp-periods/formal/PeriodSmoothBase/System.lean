module

public import PeriodSmoothBase.Principal
public import PeriodSmoothBase.Field

@[expose] public section

/-! # The localized basis system on actual relative Betti classes -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry

variable {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
    {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (p : X ⟶ Schemes.affine K) (E : Layout (A.covering p).cochains) {k : ℕ}
    (q : K) [Nontrivial (Away q)] (B : Regions (Pulled.cover p C (localize q)) (pullMap p (specMap (localize q)) f))
    (F : Layout (B.covering (pr₂ p (specMap (localize q)))).cochains)
    {n : ℕ} {u : Fin n → Away q} {d : Fin n → Derivation ℂ (Away q) (Away q)}
    (P : Variation.Chart F.base u) (hc : Coordinates u d) (β : Betti p f k)
    {r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))
    (Z : Localization.Lifted (Submonoid.powers q) d)

def vector (z : Fin r → A.Cohomology p k) (s : base K) (a : betti p f s k) (j : Fin r) :=
  A.period p E (z j) s a

omit [Nontrivial K] [Algebra.FiniteType ℂ K] [Nontrivial (Away q)] in
theorem pulled_basis :
    System (gauss (B.covering (pr₂ p (specMap (localize q)))) k) d (Z.matrix (gauss (A.covering p) k) e)
      (change A p q B ∘ e) := by
  refine Z.system _ _ _ _ fun τ σ h c => ?_
  exact base_change ((Pulled.morphism p f C (localize q)).algebraic A B)
    (Embeddings.generators _) (Embeddings.generators _) h c

include hc B F in
theorem basis_solution (hβ : TravelsOn p f k (image q P) β) :
    ∃ Y, Horizontal.Section P.domain (P.coefficients (Z.matrix (gauss (A.covering p) k) e)) Y ∧
      ∀ x ∈ place P, Y (read P x) = vector A p E e (along (principal q) x) (β (along (principal q) x)) := by
  have h := pull_travel p f (specMap (localize q)) β hβ (mapsTo_image _ (place P))
  obtain ⟨Y,hY,he⟩ := system B _ F P hc _ h (pulled_basis A p q B e Z)
  refine ⟨Y,hY,fun s hs => funext fun j => ?_⟩
  exact (he s hs j).trans (pull_value A p E q B F β (e j) s)

end SharpPeriods.Variation.Concrete


end

/-! # One intrinsic fundamental matrix for all Betti sections -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : base K} {W : Set (base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))

def Neighborhood.frame := (Localization.frame (Submonoid.powers N.q) N.d).some

def operator := N.patch.coefficients (N.frame.matrix (gauss (A.covering p) k) e)

omit [Nontrivial K] [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] in
theorem connection : Horizontal.Connection (operator N A p e) N.patch.domain :=
  N.patch.connected N.dual _ (N.frame.curvature _ _ N.dual)

theorem trajectory (β : Betti p f k) (hβ : TravelsOn p f k N.region β) :
    ∃ J, Horizontal.Section N.patch.domain (operator N A p e) J ∧
      ∀ y : N.region, J (N.index y).val = vector A p E e y.val (β y.val) := by
  let _ := (algebraMapOf N.center).toRingHom.domain_nontrivial
  let B := Pulled.regions p f C (localize N.q)
  let v := pr₂ p (specMap (localize N.q))
  let F : Layout (B.covering v).cochains := ⟨N.B,(B.layout v).space⟩
  obtain ⟨J,hJ,he⟩ := basis_solution A p E N.q B F N.patch N.dual β e N.frame hβ
  refine ⟨J,hJ,?_⟩
  rintro ⟨_,x,hx,rfl⟩
  exact (congrArg (fun c : ↥N.patch.domain => J c.val) (coordinates_eq N.q N.patch ⟨x,hx⟩)).trans (he x hx)

def Propagates (R : SharpLN.LN.Space N.n → Exponential.Mat r) :=
  ∀ β : Betti p f k, TravelsOn p f k N.region β →
    ∀ y : N.region, vector A p E e y.val (β y.val) = R (N.index y).val *ᵥ vector A p E e s (β s)

theorem propagates {R : SharpLN.LN.Space N.n → Exponential.Mat r}
    (hR : Horizontal.Fundamental N.patch.domain (operator N A p e) R) : Propagates N A p E e R := by
  intro β hβ y
  obtain ⟨J,hJ,he⟩ := trajectory N A p E e β hβ
  have h₀ := he ⟨s,N.mem⟩
  rw [N.origin] at h₀
  exact (he y).symm.trans (((connection N A p e).represent hR hJ _ (N.index y).property).trans (congrArg _ h₀))

theorem fundamental :
    ∃ R, Horizontal.Fundamental N.patch.domain (operator N A p e) R ∧ Propagates N A p E e R := by
  obtain ⟨R,hR⟩ := (connection N A p e).fundamental
  exact ⟨R,hR,propagates N A p E e hR⟩

end SharpPeriods.Variation.Concrete


end

/-! # Recovering the full ordinary functional from a basis vector -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : base K} {W : Set (base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains)
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))

def functional (y : base K) (v : Fin r → ℂ) : A.Cohomology p k →ₛₗ[(algebraMapOf y).toRingHom] ℂ where
  toFun c := ∑ i,algebraMapOf y (e.repr c i) * v i
  map_add' a b := by simp only [map_add,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' b a := by simp [Finset.mul_sum,mul_assoc]

theorem ordinary (y : base K) (a : betti p f y k) (c : A.Cohomology p k) :
    A.period p E c y a = functional A p e y (vector A p E e y a) c := by
  let H := (Embeddings.generators (A.covering p)).atlas (A.atlas p E univ)
  let x := bettiEquiv p y f E.base k a
  have hv := evaluate_sum (z:=e) H (atSlot y E.base) (E.base.store_mem bot_le) (mem_univ _) x (e.repr c)
  change (A.pairing p E (∑ j,e.repr c j • e j)).value (atSlot y E.base) x = _ at hv
  rw [e.sum_repr c] at hv
  refine hv.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg (· * vector A p E e y a i) (E.base.value_store _ (algebraMapOf y))

omit [Nontrivial K] [Algebra.FiniteType ℂ K] in
theorem functional_basis (y : base K) (v : Fin r → ℂ) (i : Fin r) :
    functional A p e y v (e i) = v i := by
  change ∑ j,algebraMapOf y (e.repr (e i) j) * v j = _
  simp [Finsupp.single_apply,apply_ite]

theorem agrees_iff (y : base K) (c : betti p f y k) (v : Fin r → ℂ) :
    vector A p E e y c = v ↔ ∀ z, A.period p E z y c = functional A p e y v z := by
  refine ⟨fun h z => h ▸ ordinary A p E e y c z,fun h => funext fun i => ?_⟩
  exact (h (e i)).trans (functional_basis A p e y v i)

end SharpPeriods.Variation.Concrete


end

/-! # Unique analytic continuation of the period functional -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Concrete

open Schemes CategoryTheory AlgebraicGeometry Matrix

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {s : base K} {W : Set (base K)} (N : Neighborhood s W)
    {X Y : Schemes.Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
    (A : Regions C f) (p : X ⟶ Schemes.affine K)
    (E : Layout (A.covering p).cochains) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
    {k r : ℕ} (e : Module.Basis (Fin r) K (A.Cohomology p k))

def Evaluates (c : betti p f s k) (V : SharpLN.LN.Space N.n → Horizontal.Vector r) :=
  ∀ y : N.region, ∀ (γ : Path s y.val), (∀ i, γ i ∈ W) →
    ∀ b, Schemes.Travels p f k γ c b → ∀ z : A.Cohomology p k,
      A.period p E z y.val b = functional A p e y.val (V (N.index y).val) z

variable (T : Cycles.Transport.Product (points p f) W) (hT : T.Joint) (c : betti p f s k)

include hT in
theorem identifies {V : SharpLN.LN.Space N.n → Horizontal.Vector r}
    (hV : Horizontal.Section N.patch.domain (operator N A p e) V) (hc : V 0 = vector A p E e s c) :
    Evaluates N A p E e c V := by
  obtain ⟨β,h₀,hβ,h⟩ := through p f W T hT (N.inside N.mem) c
  obtain ⟨J,hJ,he⟩ := trajectory N A p E e β (fun _ _ γ hγ => hβ γ fun i => N.inside (hγ i))
  have he₀ := he ⟨s,N.mem⟩
  rw [N.origin] at he₀
  have h₁ : J 0 = V 0 := he₀.trans ((congrArg (vector A p E e s) h₀).trans hc.symm)
  have hv := (connection N A p e).unique hJ hV h₁
  intro y γ hγ b hb
  rw [(h _ γ hγ b).mp hb]
  exact (agrees_iff A p E e _ _ _).mp ((he y).symm.trans (hv (N.index y).2))

include hT in
theorem branch :
    ∃ V, Horizontal.Section N.patch.domain (operator N A p e) V ∧ V 0 = vector A p E e s c ∧
      Evaluates N A p E e c V ∧
      ∀ F, Horizontal.Section N.patch.domain (operator N A p e) F →
        F 0 = vector A p E e s c → EqOn F V N.patch.domain := by
  have h := connection N A p e
  obtain ⟨V,hV,h₀⟩ := h.solve (vector A p E e s c)
  exact ⟨V,hV,h₀,identifies N A p E e T hT c hV h₀,fun _ hF he => h.unique hF hV (he.trans h₀.symm)⟩

include hT in
theorem all_initial :
    ∃ R, Horizontal.Fundamental N.patch.domain (operator N A p e) R ∧
      ∀ c, Evaluates N A p E e c (fun x => R x *ᵥ vector A p E e s c) := by
  obtain ⟨R,hR⟩ := (connection N A p e).fundamental
  exact ⟨R,hR,fun c => identifies N A p E e T hT c (hR.apply _) (by simp [hR.2.2])⟩

end SharpPeriods.Variation.Concrete
