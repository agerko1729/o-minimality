module

public import PeriodBoundaryCycles.Theorem
public import PeriodBoundaryFiltered.Strict

@[expose] public section

/-!
# Filtered extensions for all accepted geometric realizations
-/

namespace SharpPeriods.BoundaryFiltered

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal

set_option autoImplicit false

noncomputable section

/-!
## Functoriality of filtered generation
-/

section d20map

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz Nil)
open BoundaryCyclic (cover up down start following label)
variable {r s e u : ℕ} [NeZero e] [NeZero u] {A:Sq K r} {B:Sq K s} {P:Submodule O (Row K r)}
variable (h:Specializable A) (a:ℚ)

open BoundaryCyclic (meet)
variable {F:ℤ → Submodule K (Row K r)}

variable (g:Hodge A F) (P:Submodule O (Row K r))
variable {G:ℤ→Submodule K (Row K s)} (g':Hodge B G) (Q:Submodule O (Row K s))
variable {U:Rect K r s} (hu:Horizontal A B U)
local notation "f" => U.vecMulLinear.restrictScalars O

include hu in
theorem maps (hf:∀p,(meet P (F p)).map f≤meet Q (G p)) (p:ℤ) :
    (term g P p).map f≤term g' Q p := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply (startFlag g P).least A (fun p=>(term g' Q p).comap f)
  · exact fun b=>Submodule.map_le_iff_le_comap.mp ((hf b).trans ((startFlag g' Q).base B b))
  intro b x hx
  change U.vecMulLinear (derivation A x)∈term _ _ _
  rw [BoundaryMinimal.commutes hu]
  exact (startFlag g' Q).filtered B b hx

include hu in
theorem map_eq (hf:∀p,(meet P (F p)).map f=meet Q (G p)) (p:ℤ) :
    (term g P p).map f=term g' Q p := by
  refine le_antisymm (maps g P g' Q hu (fun p=>(hf p).le) p) ?_
  apply (startFlag g' Q).least B (fun p=>(term g P p).map f)
  · exact fun b=>(hf b).ge.trans (Submodule.map_mono ((startFlag g P).base A b))
  rintro b _ ⟨v,hv,rfl⟩
  exact ⟨_,(startFlag g P).filtered A b hv,BoundaryMinimal.commutes hu v⟩

structure Presentation : Prop where
  good : Good A (flag g P)
  unique : ∀L,Normal h g P L ↔ L=flag g P
  localizes : ∀p x,x∈F p ↔ ∃n:ℕ,X^n • x∈term g P p
  order : ∀b,F b=⊥→∀p n,b≤p+(n:ℕ)+1 → term g P p=((startFlag g P).level A n).term p
  logarithmic : ∀b:ℚ,V A b≤P→∀p,V A b⊓term g P p=meet (V A b) (F p) ∧
    graded b g P p=induced A b (F p) ∧ V A (b+1)⊓term g P p=lower (V A b⊓term g P p) X ∧
    (graded b g P p).map (forward h b)=graded (b+1) g P p
  negative : ∀b:ℚ,b≤0→P≤higher A b→∀p,
    (graded (b+1) g P (p+1)).map (backward h b)=graded b g P p
  maps : ∀(s:ℕ)(B:Sq K s)(G:ℤ→Submodule K (Row K s))(g':Hodge B G)(Q:Submodule O (Row K s))
    (U:Rect K r s),Horizontal A B U → (∀p,(meet P (F p)).map (U.vecMulLinear.restrictScalars O)=meet Q (G p)) →
    ∀p,(term g P p).map (U.vecMulLinear.restrictScalars O)=term g' Q p

theorem presentation (hp:Cut A P) : Presentation h g P :=
  ⟨good h g P (hp.right h), fun L=>⟨unique h g P hp L,fun he=>he.symm ▸ normal h g P⟩,
    localizes g P (hp.full h),fun b hb p n=>enough _ A (seed_bot g P b hb) n p,
    fun b hb p=>⟨equals g P hb p,logarithmic b g P hb p,t_step h b g P hb p,t_graded h b g P hb p⟩,
    fun b=>d_graded h b g P,fun _ _ _ g' Q _=>map_eq g P g' Q⟩

structure Extensions : Prop where
  localization : Presentation h g (V A 0)
  direct : (flag g (V A 0)).total = ⊤
  intermediate : Presentation h g (higher A 0)
  middle : (flag g (higher A 0)).total = BoundaryMinimal.middle A
  exceptional : ∀p,(graded 0 g (higher A 0) p).map (forward h 0) =
    (induced A (0+1) (F (p+1))).map (N h (0+1))

theorem extensions : Extensions h g :=
  ⟨presentation h g _ (Or.inl rfl),(exhaust g _).trans (localized h),presentation h g _ (Or.inr rfl),
    exhaust g _,vanishing h g⟩

end d20map

/-!
## The Hodge step on the actual vanishing cohomology
-/

section d20betti

theorem map_intertwines {L H:Type} [AddCommGroup L] [AddCommGroup H] [Module ℂ L] [Module ℂ H]
    (f:L→ₗ[ℂ]H) (N:Module.End ℂ L) (B:Module.End ℂ H) {c:ℂ} (hc:c≠0)
    (h:∀v,B (f v)=c • f (N v)) (G:Submodule ℂ L) : (G.map N).map f=(G.map f).map B := by
  apply le_antisymm
  · rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact (((G.map f).map B).smul_mem_iff hc).mp (by
      rw [←h]
      exact ⟨_,⟨v,hv,rfl⟩,rfl⟩)
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  rw [h]
  exact ((G.map N).map f).smul_mem _ ⟨_,⟨v,hv,rfl⟩,rfl⟩

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)

open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')

include h in
theorem hodge : Hodge (matrix D J a) (flagF T D J a) := by
  have ht := BoundaryMixed.all_flags T D J h a
  exact ⟨ht.1,ht.2.2.1,ht.2.2.2.1,fun p=>(BoundaryConnection.hodge T D h J a p).2⟩

local notation "Z" => BoundaryCycles.nearby D J G Y a' ha (0+1)
local notation "f" => hodge T D h J G.toGerm.germ
local notation "s" => BoundaryNearby.regular D J G.toGerm.germ
local notation "Nc" => AdmissibleBetti.NC P (loop D J G Y a' ha)
abbrev limitSpace (B:HodgeWeights.Flag P) := Z ⊓
  (limit D J G.toGerm Q B).comap (H D J G Y z).symm.toLinearMap

variable (u:Gr (matrix D J G.toGerm.germ) (0+1) ≃ₗ[ℂ] BoundaryCycles.nearby D J G Y a' ha (0+1))
def intoBetti := (Z).subtype.comp u.toLinearMap
def fromVanishing := (intoBetti D J G Y a' ha u).comp (forward s 0)
def Identifies := BoundaryCycles.Identification T D J G Y Q a' ha (0+1) u ∧
  Injective (fromVanishing D J G Y a' ha u) ∧
  (grade A 0 (BoundaryMinimal.middle A)).map (fromVanishing D J G Y a' ha u)=(Z).map Nc ∧
  ∀p,(graded 0 f (higher A 0) p).map (fromVanishing D J G Y a' ha u)=
    (limitSpace D J G Y Q a' ha (T.G (p+1))).map Nc

theorem betti : ∃u,Identifies T D h J G Y Q a' ha u := by
  obtain ⟨v,hv⟩ := BoundaryCycles.comparison T D h J G Y Q a' ha (0+1) (by norm_num)
  let m := intoBetti D J G Y a' ha v
  have hi : Injective m := Subtype.val_injective.comp v.injective
  have ht : (⊤:Submodule ℂ (Gr A (0+1))).map m=Z := by
    apply le_antisymm
    · rintro _ ⟨x,_,rfl⟩;exact (v x).prop
    intro y hy
    obtain ⟨x,hx⟩ := v.surjective ⟨y,hy⟩
    exact ⟨x,Submodule.mem_top,congrArg Subtype.val hx⟩
  have hs (p:ℤ) : (induced A (0+1) (flagF T D J G.toGerm.germ p)).map m=
      limitSpace D J G Y Q a' ha (T.G p) := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨(v x).prop,(hv.2.1 _ _).mpr hx⟩
    rintro y ⟨hy,hz⟩
    obtain ⟨x,hx⟩ := v.surjective ⟨y,hy⟩
    refine ⟨x,(hv.2.1 _ _).mp ?_,congrArg Subtype.val hx⟩
    rw [hx]
    exact hz
  have hm := map_intertwines m (N s (0+1)) Nc (neg_ne_zero.mpr Exponential.turn_ne_zero) hv.1
  refine ⟨v,hv,hi.comp (t_iso s 0).1,?_,?_⟩
  · rw [fromVanishing,Submodule.map_comp,image_N,LinearMap.range_eq_map]
    exact (hm ⊤).trans (by rw [ht])
  intro p
  rw [fromVanishing,Submodule.map_comp,BoundaryFiltered.vanishing]
  exact (hm _).trans (by rw [hs])

end d20betti

/-!
## Filtered extensions for all accepted geometric realizations
-/

section d20cert

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)

open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')

structure Realized : Prop where
  germs : ∀(J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K),Extensions (BoundaryNearby.regular D J a) (hodge T D h J a)
  cycles : ∀(J:AlgebraicBundle.Chart D.image.M)(c:ℝ)(G:BoundaryTransport.Tube J.ring c)(Y:Solution D J G.toGerm c)
    (e:ℕ)[NeZero e](he:0<e)(Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    (z:ℂ)(γ:Path z (z+1))(hγ:upper γ),∃u,Identifies T D h J G Y Q γ hγ u

theorem realized : Realized T D h :=
  ⟨fun _ _=>extensions _ _,fun J _ G Y _ _ _ Q _ γ hγ=>betti T D h J G Y Q γ hγ⟩

def Claims : Prop :=
  (∀(r:ℕ)(B:Sq K r)(F:ℤ→Submodule K (Fin r→K))(g:Specializable B)(f:Hodge B F),Extensions g f) ∧
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k)(h:MixedFlags.Accepted T D),Realized T D h

theorem verified : Claims := ⟨fun _ _ _ g f=>extensions g f,fun _ _ _ _ D _ _ T=>realized T D⟩

end d20cert

end
end SharpPeriods.BoundaryFiltered
