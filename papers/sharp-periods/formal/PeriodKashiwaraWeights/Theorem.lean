module

public import PeriodKashiwaraWeights.Open

@[expose] public section

/-!
# Canonical weights compatible with both Hodge flags and the monodromy filtration
-/

noncomputable section

namespace SharpPeriods.KashiwaraWeights

open Set Function Module
open scoped Classical
set_option autoImplicit false

open KashiwaraGlue (Flag Bounded Relative glue)
open MixedSubobjects (System Maps)
open KashiwaraGlue (Data Support)
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {g : E →ₗ[ℂ] V} {W : Flag ℂ V}



open MixedSubobjects (ofMixed)
open KashiwaraBetti (twist)
open KashiwaraGlue (openStar openShriek)

structure Glued (H : System V) (J : System E) (f : V →ₗ[ℂ] E) (g : E →ₗ[ℂ] V) (W : Flag ℂ V) : Prop where
  unique : ∀ L, Support f g W L ∧ Relative (f.comp g) L J.M ↔ L=glue f g W J.M
  sub : ∀ k,J.Sub (glue f g W J.M k)
  interval : ∀ k l,k≤l → ∀ j,DeligneGeometry.Opposed
    (KashiwaraLimit.flags J.X (glue f g W J.M k) (glue f g W J.M l))
    (KashiwaraLimit.grade J.M (glue f g W J.M k) (glue f g W J.M l)) j
  joint : ∀ s p i k,J.F s p⊓(J.M i⊓glue f g W J.M k) =
    (H.F s p⊓(H.M i⊓W (k-1))).map f ⊔ J.F s p⊓(J.M i⊓KashiwaraGlue.supported g W J.M k)

theorem HodgeData.glued (h : HodgeData H J f g W) : Glued H J f g W :=
  ⟨KashiwaraGlue.verified.canonical h.data,h.sub,h.interval,h.joint⟩

structure Extensions {L : Set V} (Z : DeligneGeometry.Mixed L) (W : Flag ℂ V) (N : End ℂ V) : Prop where
  openMaps : KashiwaraGlue.Open N W Z.W
  star : Glued (ofMixed Z) (ofMixed (twist Z 1)) N LinearMap.id W
  shriek : Glued (ofMixed Z) (ofMixed Z) LinearMap.id N W
  middle : ∀ k,(ofMixed Z).Sub (openStar N W Z.W k⊓N.range)
  strict : ∀ k i s p,(Z.flags.flag s p ⊓ (Z.W i ⊓ openShriek N W Z.W k)).map N =
      Z.flags.flag s (p-1) ⊓ (Z.W (i-2) ⊓ (openStar N W Z.W k ⊓ N.range))

theorem Nearby.extensions {L : Set V} {Z : DeligneGeometry.Mixed L} {N : End ℂ V} (h : Nearby Z W N) :
    Extensions Z W N :=
  ⟨KashiwaraGlue.verified.extensions h.relative,h.star.glued,h.shriek.glued,
    fun k => (h.strict k) ▸ h.operate.map (h.shriek.sub k),h.joint⟩

structure Claims : Prop where
  chain : ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {l : ℕ}
    {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ},Chain W c → ∀ N M,
      RelativeMonodromy.Relative N W c M ↔ Relative N (steps W c) M
  glue : ∀ {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
    {H : System V} {J : System E} {f : V →ₗ[ℂ] E} {g : E →ₗ[ℂ] V} {W : Flag ℂ V},
    HodgeData H J f g W → Glued H J f g W
  extensions : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {Z : DeligneGeometry.Mixed L}
    {W : Flag ℂ V} {N : End ℂ V}, Nearby Z W N → Extensions Z W N

theorem verified : Claims :=
  ⟨fun a _ _ => ⟨a.forward,a.reverse⟩,fun h => h.glued,fun h => h.extensions⟩


end SharpPeriods.KashiwaraWeights
