module

public import PeriodDeligneGridMap
public import PeriodDeligneTerms

@[expose] public section

/-! # A map between two scheme diagrams and its expression in local rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCanonical
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

structure Motion (p:Faces H G) (B:Objects G) (D:Objects H) where
  g : ∀i,D.X i ⟶ B.X (p.node i)
  comm : ∀i j e,g j ≫ B.f _ _ (p.edge i j e)=D.f i j e ≫ g i

namespace Motion
def id (B:Objects G) : Motion (Faces.identity G) B B where
  g _ := 𝟙 _
  comm i j e := (Category.id_comp (B.f i j e)).trans (Category.comp_id _).symm

abbrev move (v:Motion p B D) : Move p (system B) (system D) where
  g i := continuousMap (v.g i)
  comm i j e := by
    apply ContinuousMap.ext
    intro x
    change (x ≫ v.g j) ≫ B.f _ _ (p.edge i j e)=(x ≫ D.f i j e) ≫ v.g i
    rw [Category.assoc,Category.assoc,v.comm]
theorem self (B:Objects G) : (id B).move=Move.identity (system B) := by
  have e : (id B).move.g=(Move.identity (system B)).g :=
    funext fun _ => ContinuousMap.ext (fun x => Category.comp_id x)
  generalize (id B).move = a,Move.identity (system B) = b at *
  cases a;cases b;cases e;rfl
end Motion

structure Trace (v:Motion p B D) (A:SchemesAt L) (C:SchemesAt U)
    (q:Faces (shape n) (shape m)) where
  f : ∀i l,(A (p.node i) (q.node l)).ring →ₐ[ℂ] (C i l).ring
  law : ∀i l,specMap (f i l) ≫ (A (p.node i) (q.node l)).into=(C i l).into ≫ v.g i

theorem inside (A:SchemesAt L) (i l j) (e:(shape m).Edge l j) :
    specMap ((charts A i).abs.map l j e) ≫ (A i l).into=(A i j).into := by
  change specMap ((A i).restriction l j (Cech.adj e).subset) ≫ _=_
  rw [Regions.restriction,spec_recover,Regions.arrow_fac]

theorem agrees {A R S T:Type} [CommRing A] [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ A] [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T]
    {X Y Z W:Space} {a:affine A⟶X} {b:affine R⟶Y} {c:affine S⟶Z} {d:affine T⟶W}
    {f:A→ₐ[ℂ] R} {g:A→ₐ[ℂ] S} {r:R→ₐ[ℂ] T} {t:S→ₐ[ℂ] T}
    {u:Y⟶X} {v:Z⟶X} {w:W⟶Y} {y:W⟶Z}
    (e:specMap f ≫ a=b ≫ u) (e':specMap g ≫ a=c ≫ v)
    (s:specMap r ≫ b=d ≫ w) (s':specMap t ≫ c=d ≫ y) (l:w ≫ u=y ≫ v) :
    specMap (r.comp f) ≫ a=specMap (t.comp g) ≫ a := by
  rw [spec_comp,spec_comp,Category.assoc,Category.assoc,e,e',
    ←Category.assoc,←Category.assoc,s,s',Category.assoc,Category.assoc,l]

namespace Trace
variable {v:Motion p B D} {A:SchemesAt L} {C:SchemesAt U}
    {q:Faces (shape n) (shape m)} (t:Trace v A C q) (h:Cancel B) (r:Cancel D)

def link : Link (grid A h) (grid C r) p q where
  f := t.f
  outer i j e l := by
    change (t.f j l).comp ((links A _ _ (p.edge i j e)).map (q.node l))=
      ((links C i j e).map l).comp (t.f i l)
    apply spec_inj
    apply (A (p.node i)).inject (q.node l)
    exact agrees (DeligneTerms.law A _ _ _ _) (t.law i l) (t.law j l) (DeligneTerms.law C i j e l)
      (v.comm i j e)
  inner i l j e := by
    change (t.f i j).comp ((charts A _).abs.map _ _ (q.edge l j e))=
      ((charts C i).abs.map l j e).comp (t.f i l)
    apply spec_inj
    apply (A (p.node i)).inject (q.node l)
    exact agrees ((inside A _ _ _ _).trans (Category.comp_id _).symm) (t.law i l) (t.law i j)
      ((inside C i l j e).trans (Category.comp_id _).symm) ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem represents : (t.link h r).Represents (model A h) (model C r) v.move := by
  intro i l
  apply ContinuousMap.ext
  intro x
  let y : (C i l).ring →ₐ[ℂ] ℂ := x
  change specMap (y.comp (t.f i l)) ≫ (A _ _).into=(specMap y ≫ (C i l).into) ≫ v.g i
  rw [spec_comp,Category.assoc,Category.assoc,t.law]
end Trace

end SharpPeriods.DeligneCanonical


end

/-! ## Comparing two presentations of a scheme diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCanonical
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

section
variable {v:Motion p B D} {A:SchemesAt L} {C:SchemesAt U}
    {q:Faces (shape n) (shape m)} (t:Trace v A C q) (h:Cancel B) (r:Cancel D)
    [∀i,Pure (B.X i)] [∀i,Pure (D.X i)] (u:DeligneRational.Defined G) (w:DeligneRational.Defined H)
    (E:Frames A) (F:Frames C)
    {X Y:TopCat.{0}} {M:Set X} {N:Set Y} {f:∀i,C((system B).X i,X)} {g:∀i,C((system D).X i,Y)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k) (s:Hyperdescent.Pair.Resolves (system D) N g k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair N) k)]
attribute [local instance] DeligneTerms.finite

def Trace.morphism (c:DeligneRational.dual M k →ₗ[ℂ] DeligneRational.dual N k)
    (b:MapsTo c (RelativeBetti.lattice (Cycles.Transport.pair M) k)
      (RationalHodge.fractions (RelativeBetti.lattice (Cycles.Transport.pair N) k)))
    (z:∀x,DeligneRational.comparison r.system s (v.move.betti h.system r.system k x)=
      c (DeligneRational.comparison h.system l x)) :
    (object A h u E l).Morphism (object C r w F s) c :=
  (t.link h r).morphism (t.represents h r) l s
    ((model A h).descent (frames A h E) (smooth A h) h.system (DeligneCech.defined m) (criteria A h E))
    ((model C r).descent (frames C r F) (smooth C r) r.system (DeligneCech.defined n) (criteria C r F)) u w c b z
end

variable {P:B.Layout n} {a:Fin n→Fin m} (b:StrictMono a)
    (e:∀i,CoverIndependence.Refines a (L.C i) (P.C i)) (A:SchemesAt L) (C:SchemesAt P)
def refine' : Trace (Motion.id B) A C (cech b) where
  f i := (e i).map (A i) (C i)
  law i l := by
    change specMap ((e i).map (A i) (C i) l) ≫ (A i (Cech.Change.target a l)).into=
      (C i l).into ≫ 𝟙 _
    rw [CoverIndependence.Refines.map,spec_recover,CoverIndependence.Refines.fac,Category.comp_id]

variable (h:Cancel B) [∀i,Pure (B.X i)] (u:DeligneRational.Defined G)
    (E:Frames A) (F:Frames C) {X:TopCat.{0}} {M:Set X} {f:∀i,C((system B).X i,X)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]

include b e in
theorem refinement : mixed A h u E l=mixed C h u F l := by
  apply DeligneGeometry.Model.independent
  refine (refine' b e A C).morphism h h u u E F l l LinearMap.id ?_ ?_
  · exact fun _ z => ⟨1,by decide,by simpa using z⟩
  intro x
  rw [Motion.self,Move.self];rfl

end SharpPeriods.DeligneCanonical


end

/-! ## Cover independence of the two intrinsic filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCanonical
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

abbrev united (L:B.Layout m) (P:B.Layout n) : B.Layout (m+n) where
  C i := CoverIndependence.both (L.C i) (P.C i)
  maps i j e l := by
    refine Fin.addCases (fun x => ?_) (fun x => ?_) l
    · rw [←CoverIndependence.first,←CoverIndependence.first];exact L.maps i j e x
    rw [←CoverIndependence.second,←CoverIndependence.second];exact P.maps i j e x

variable {P:B.Layout n} (A:SchemesAt L) (C:SchemesAt P)
    (h:Cancel B) [∀i,Pure (B.X i)] (u:DeligneRational.Defined G)
    (E:Frames A) (F:Frames C) {X:TopCat.{0}} {M:Set X} {f:∀i,C((system B).X i,X)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]

theorem independent : mixed A h u E l=mixed C h u F l := by
  let T := regions (united L P)
  have a := refinement (B:=B) (L:=united L P) (P:=L) (Fin.strictMono_castAdd n) (fun i => (CoverIndependence.first (L.C i) (P.C i)).refines)
    T A h u (reference T) E l
  have b := refinement (B:=B) (L:=united L P) (P:=P) (Fin.strictMono_natAdd m) (fun i => (CoverIndependence.second (L.C i) (P.C i)).refines)
    T C h u (reference T) F l
  exact a.symm.trans b

abbrev Mixed (M:Set X) (k:ℕ) := DeligneGeometry.Mixed (RelativeBetti.lattice (Cycles.Transport.pair M) k)
def Canonical (t:Mixed M k) :=
  ∀m (L:B.Layout m) (A:SchemesAt L) (E:Frames A),t=mixed A h u E l

theorem determines (g:B.HasLayouts) : ∃!t,Canonical h u l t := by
  obtain ⟨s,⟨V⟩⟩ := g
  let A := regions V
  exact ⟨mixed A h u (reference A) l,fun _ _ C F => independent A C h u (reference A) F l,fun _ e => e s V A _⟩

def canonical (g:B.HasLayouts) : Mixed M k := (determines h u l g).choose
theorem computes (g:B.HasLayouts) : canonical h u l g=mixed A h u E l :=
  (determines h u l g).choose_spec.1 _ L A E

theorem existsUnique (g:∀i,AF (B.X i)) : ∃!t,Canonical h u l t := determines h u l (B.exists_cover (B.of_AF g))

structure Claims : Prop where
  independent : ∀{G:Diagram.Shape}{B:Objects G}{m n:ℕ}{L:B.Layout m}{P:B.Layout n}
    (A:SchemesAt L) (C:SchemesAt P) (h:Cancel B) [∀i,Pure (B.X i)] (u:DeligneRational.Defined G)
    (E:Frames A) (F:Frames C) {X:TopCat.{0}} {M:Set X} {f:∀i,C((system B).X i,X)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)],mixed A h u E l=mixed C h u F l
  canonical : ∀{G:Diagram.Shape}{B:Objects G} (h:Cancel B) [∀i,Pure (B.X i)] (u:DeligneRational.Defined G)
    {X:TopCat.{0}} {M:Set X} {f:∀i,C((system B).X i,X)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)],
    (∀i,AF (B.X i)) → ∃!t,Canonical h u l t

theorem verified : Claims := ⟨@independent,@existsUnique⟩

end SharpPeriods.DeligneCanonical
