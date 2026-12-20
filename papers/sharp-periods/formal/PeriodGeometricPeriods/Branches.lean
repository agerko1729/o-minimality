module

public import PeriodGeometricPeriods.Classes

@[expose] public section

/-!
# Flat cycle classes and scalar continuation from initial cycles
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
open SharpLN.LN
variable {k v : ℕ}

variable (U : Locus.Domain S k) (a : Reading P k v) (f : RealSpace k → Hodge.Vec v)

def From (x : U) (b : P.cycles x.val.2) := ∀ (y : U) (γ : Path x y) (c : P.cycles y.val.2),
  P.Travels (γ.map (Locus.up U).continuous) b c → a y.val.1 y.val.2 c = f y.val.1

/-- Scalar continuation may be single valued even when the
transported homology class depends on the path. -/
def Branch := ∀ x : U, ∃ b, From P U a f x b

def Flat (b : ∀ x : U, P.cycles x.val.2) :=
  ∀ (x y : U) (γ : Path x y), P.Travels (γ.map (Locus.up U).continuous) (b x) (b y)

namespace Image
variable {P} (D : Image P)

theorem from_iff (x : U) (b : P.cycles x.val.2) :
    From P U a f x b ↔
      Locus.From U (D.reading a) D.F (fun t v => v = f t) x (D.dual x.val.2 b) := by
  constructor
  · intro h y q
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    obtain ⟨c,hc⟩ := (D.dual y.val.2).surjective (Locus.carry U D.F (.mk γ) (D.dual x.val.2 b))
    rw [← hc,D.read]
    exact h y γ c ((D.travel_iff _ b c).mpr hc)
  · intro h y γ c ht
    have he : D.dual y.val.2 c = Locus.carry U D.F (.mk γ) (D.dual x.val.2 b) := D.travel _ ht
    rw [← D.read a,he]
    exact h y (.mk γ)

theorem branch_iff : Branch P U a f ↔ Locus.Single U (D.reading a) D.F f := by
  constructor
  · intro h x
    obtain ⟨b,hb⟩ := h x
    exact ⟨_,(D.from_iff U a f x b).mp hb⟩
  intro h x
  obtain ⟨v,hv⟩ := h x
  obtain ⟨b,rfl⟩ := (D.dual x.val.2).surjective v
  exact ⟨b,(D.from_iff U a f x b).mpr hv⟩

include D in
theorem based {ι : Type*} (x : ι → U) (b : ∀ i, P.cycles (x i).val.2)
    (cover : ∀ y, ∃ i, Joined (x i) y) (h : ∀ i, From P U a f (x i) (b i)) :
    Branch P U a f :=
  (D.branch_iff U a f).mpr (Locus.based U _ D.F x (fun i => D.dual _ (b i)) cover
    (fun i => (D.from_iff U a f _ _).mp (h i)))

include D in
theorem flat {b : ∀ x : U, P.cycles x.val.2} (hb : Flat P U b)
    (h : ∀ x : U, a x.val.1 x.val.2 (b x) = f x.val.1) : Branch P U a f := by
  refine fun x => ⟨b x,fun y γ c hc => ?_⟩
  rw [(D.dual _).injective ((D.travel _ hc).trans (D.travel _ (hb x y γ)).symm)]
  exact h y

end Image

end SharpPeriods.GeometricPeriods
