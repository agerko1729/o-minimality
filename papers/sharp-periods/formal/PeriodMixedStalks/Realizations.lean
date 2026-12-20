module

public import PeriodMixedStalks.Points

@[expose] public section

/-!
# Transferring the algebraic stalk criterion through the rational derived comparison
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle GeometricPeriods HodgeBundles PerversePeriods
open PerverseMorphisms (arrow Flags response Mixed)
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
  {A : Realization P d} {B : Realization Q d} {l : ℕ} {k : ℕ → ℤ}
  {H : Flags A l k} {J : Flags B l k} {f : arrow A B} {g : higher P ⟶ higher Q}

variable (h : Mixed f g H J) (x : Schemes.Point S)

include h

theorem responds (u : germs A.M x) :
    read B.image x (Map.stalk f.val (Schemes.origin x) u) = response g x (read A.image x u) := by
  obtain ⟨U,hx,a,rfl⟩ := A.M.presheaf.exists_germ_eq u
  have he : Map.stalk f.val _ (Stalk.germ A.M _ hx a) = Stalk.germ B.M _ hx (Map.app f.val U a) :=
    Map.germ f.val _ hx a
  change read B.image x (Map.stalk f.val _ (Stalk.germ A.M _ hx a)) = _
  rw [he]
  exact (read_germ B.image x hx _).trans
    ((h.sections a x).symm.trans (congrArg (response g x) (read_germ A.image x hx a).symm))

variable (V W : Part A.M) (X Y : Part B.M)

theorem filtered (hv : Into f.val V X) (hw : Into f.val W Y) (hl : ∀ x,Lifts A.image x V W)
    (hr : ∀ x,(fiber A.image x V ⊓ fiber A.image x W).map (response g x) =
      fiber B.image x X ⊓ fiber B.image x Y ⊓ (response g x).range) : Strict f.val V W X Y :=
  strict f.val V W X Y hv hw fun x =>
    lift_strict A.image B.image f.val V W X Y x (response g x) f.prop hv hw
      (responds h x) (hl x) (hr x)

theorem one (hv : Into f.val V X)
    (hr : ∀ x,(fiber A.image x V).map (response g x) = fiber B.image x X ⊓ (response g x).range) :
    Strict f.val V V X X :=
  filtered h V V X X hv hv (fun x => single A.image x V) fun x => by
    simpa only [inf_idem] using hr x

end SharpPeriods.MixedStalks
