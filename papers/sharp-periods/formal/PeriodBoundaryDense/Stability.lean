module

public import PeriodBoundaryDense.Approximation
public import PeriodGeometricAffine.Integral

@[expose] public section

/-!
# The same nilpotent logarithmic frame and residue survive sufficiently close perturbations
-/

namespace SharpPeriods.BoundaryDense

open Set Function Filter Topology CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryRegular

set_option autoImplicit false

noncomputable section

/-!
## Constancy of individual and joint ranks on integral frames of the base
-/

section d28ranks

open BoundaryMixed AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)

variable [IsDomain J.ring]
theorem constant {Q:HodgeWeights.Flag P}(hQ:MixedFlags.Constant Q)
    (x y:RationalEtale.Pt J.ring) : MixedFlags.rank Q (Op.point J.U x)=MixedFlags.rank Q (Op.point J.U y) := by
  let u:=enter J.U
  obtain ⟨V,hV,v⟩ := MixedFlags.area (hQ (Op.point J.U x))
  obtain ⟨W,hW,w⟩ := MixedFlags.area (hQ (Op.point J.U y))
  let _ : PreirreducibleSpace (Schemes.affine J.ring).left := inferInstanceAs (PreirreducibleSpace (PrimeSpectrum J.ring))
  have ha : (u.left ⁻¹' (V : Set X.left)).Nonempty := ⟨FieldPoint.center (Schemes.specMap x),hV⟩
  have hb : (u.left ⁻¹' (W : Set X.left)).Nonempty := ⟨FieldPoint.center (Schemes.specMap y),hW⟩
  obtain ⟨z,hz⟩ := nonempty_preirreducible_inter (V.isOpen.preimage u.left.continuous)
      (W.isOpen.preimage u.left.continuous) ha hb
  obtain ⟨p,hp,_⟩ := MixedStalks.specializes (u.left z) (U:=V⊓W) hz
  exact (v p hp.1).symm.trans (w p hp.2)

theorem dimensions {Q:HodgeWeights.Flag P}(hQ:MixedFlags.Constant Q)
    (G H:Germ J.ring){A B:Submodule K (Fin J.r→K)}
    (ha:BoundarySpaces.Realizes A (fun z=>atFiber D.image J (G.point z) Q))
    (hb:BoundarySpaces.Realizes B (fun z=>atFiber D.image J (H.point z) Q)) :
    Module.finrank K A=Module.finrank K B := by
  obtain ⟨z,hg,hh⟩ := (ha.rank.and hb.rank).exists
  rw [←hg,←hh,atFiber,atFiber,LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq]
  exact constant D J hQ _ _

variable (a b:J.ring→ₐ[ℂ]K)
theorem rank {Q:HodgeWeights.Flag P}(hQ:HodgeFlags.Step D.image Q) :
    Module.finrank K (generic D.image J a Q)=Module.finrank K (generic D.image J b Q) := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨H,rfl⟩ := models b
  exact dimensions D J (MixedFlags.locally_constant _ _ hQ) G H (realizes _ _ _ hQ) (realizes _ _ _ hQ)

include h in
theorem joint (p:ℤ)(i:Fin (l+1)) :
    Module.finrank K ↥(flagF T D J a p⊓flagW T D J a i)=
      Module.finrank K ↥(flagF T D J b p⊓flagW T D J b i) := by
  have hr:=MixedFlags.constancy T.graded h.rising (decreases T h) D.image (weight T h) h.filtered.step i p
  have hh (G:Germ J.ring) : BoundarySpaces.Realizes (flagF T D J G.germ p⊓flagW T D J G.germ i)
      (fun z=>atFiber D.image J (G.point z) (T.W i⊓T.G p)) := by
    refine ((realizes D.image J G (h.filtered.step p)).inf (realizes _ _ _ (weight T h i))).congr (.of_forall fun z=>?_)
    simp only [atFiber,Pi.inf_apply,Submodule.map_inf _ (BoundaryMixed.read D.image J (G.point z)).injective]
    exact inf_comm _ _
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨H,rfl⟩ := models b
  exact dimensions D J hr G H (hh G) (hh H)

end d28ranks

/-!
## Stability of central flag values under approximations with constant rank
-/

section d28central

open Matrix SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r : ℕ}
open BoundaryFlag (rows act)
open BoundaryDensity (Modules fiber row_mem apply_limit)
variable {R : Type} [CommRing R]
def Approaches (f:R→+*K)(g:ℕ→(R→+*K)) := ∀x,Converges (fun k=>g k x) (f x)
namespace Approaches
variable {f : R →+* K} {g : ℕ→(R →+* K)} (h : Approaches f g) (P : Modules R r)
include h
theorem lifts {x : Row K r} (hx : x∈fiber f P) :
    ∃y : ℕ→Row K r,(∀k,y k∈fiber (g k) P) ∧ ∀i,Converges (fun k=>y k i) (x i) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    exact ⟨_,fun k=>row_mem (g k) hv,fun i=>h (v i)⟩
  | zero => exact ⟨_,fun k=>(fiber (g k) P).zero_mem,fun _=>Converges.const 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨x,hx,px⟩ := hx
    obtain ⟨y,hy,py⟩ := hy
    exact ⟨_,fun k=>(fiber (g k) P).add_mem (hx k) (hy k),fun i=>(px i).add (py i)⟩
  | smul a x _ hx =>
    obtain ⟨x,hx,px⟩ := hx
    exact ⟨_,fun k=>(fiber (g k) P).smul_mem a (hx k),fun i=>(Converges.const a).mul (px i)⟩

variable {U : Sq K r} (hu : IsUnit U)

theorem belongs {x : Row ℂ r} (hx : x∈place.limit (act (right U hu) (fiber f P))) :
    ∀ᶠk in atTop,x∈place.limit (act (right U hu) (fiber (g k) P)) := by
  obtain ⟨v,⟨t,ht,he⟩,rfl⟩ := hx
  obtain ⟨y,hy,hc⟩ := h.lifts P ht
  have ha (j) : Converges (fun k=>(y k ᵥ* U) j) (inc (v j)) := by
    rw [←show (t ᵥ* U) j=inc (v j) from congrFun he j]
    exact Converges.sum Finset.univ fun i=>(hc i).mul (Converges.const (U i j))
  filter_upwards [eventually_all.mpr fun j=>apply_limit (ha j)] with k hk
  choose w hw hw' using hk
  exact ⟨w,⟨y k,hy k,(funext hw).symm⟩,funext hw'⟩

theorem central (hrank:∀ᶠk in atTop,Module.finrank K (fiber (g k) P)=Module.finrank K (fiber f P)) : ∀ᶠk in atTop,place.limit (act (right U hu) (fiber (g k) P)) =
    place.limit (act (right U hu) (fiber f P)) := by
  let Q := place.limit (act (right U hu) (fiber f P))
  obtain ⟨S,hS⟩ := IsNoetherian.noetherian Q
  have hi (v:S) := h.belongs P hu (x:=v.val) (show v.val∈Q from hS ▸ Submodule.subset_span v.prop)
  filter_upwards [eventually_all.mpr hi,hrank] with k hk hr
  symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · change Q≤_
    rw [←hS,Submodule.span_le]
    exact fun _ hx=>hk ⟨_,hx⟩
  rw [place.rank,place.rank,act,act,LinearEquiv.finrank_map_eq,LinearEquiv.finrank_map_eq,hr]
end Approaches

end d28central

/-!
## The same nilpotent logarithmic frame and residue survive sufficiently close perturbations
-/

section d28gauge

open Matrix SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (cover)
open BoundaryResidue (Frame)
open BoundaryPull (nz)
variable {r e:ℕ}[NeZero e]

theorem cover_small {n:ℕ}{x:K}(h:Small n x) : Small n ((cover e).field x) := by
  obtain ⟨v,rfl⟩ := h
  have hx : Small (e*n) ((cover e).field (BoundaryPull.t^n * inc v)) := by
    refine ⟨(cover e).ring v,?_⟩
    rw [map_mul,map_pow,BoundaryPull.power_parameter,←pow_mul,(cover e).square]
  exact hx.lower (Nat.le_mul_of_pos_left _ (NeZero.pos e))

theorem change {u:ℕ→K}{x:K}(h:Converges u x) :
    Converges (fun k=>(cover e).field (u k)) ((cover e).field x) := by
  intro n
  filter_upwards [h n] with k hk
  rw [←map_sub]
  exact cover_small hk

abbrev Moves (f:ℕ→Sq K r)(A:Sq K r) := ∀i j,Converges (fun k=>f k i j) (A i j)

theorem Moves.const (A:Sq K r) : Moves (fun _=>A) A := fun _ _=>Converges.const _
variable {f g:ℕ→Sq K r}{A B:Sq K r}

theorem Moves.mul (h:Moves f A)(v:Moves g B) : Moves (fun k=>f k*g k) (A*B) :=
  fun i j=>Converges.sum Finset.univ fun a=>(h i a).mul (v a j)
theorem Moves.sub (h:Moves f A)(v:Moves g B) : Moves (fun k=>f k-g k) (A-B) := by
  simp only [sub_eq_add_neg]
  exact fun i j=>(h i j).add (v i j).neg
theorem Moves.apply (h:Moves f A) : Moves (fun k=>(cover e).apply (f k)) ((cover e).apply A) :=
  fun i j=>(Converges.const _).mul (change (e:=e) (h i j))

def gauged (U:(Sq K r)ˣ)(B:Sq K r) := (↑U⁻¹:Sq K r)*(B*U.val - U.val.map euler.op)

theorem gauged_iff (U:(Sq K r)ˣ)(B C:Sq K r) :
    Horizontal B C U.val ↔ gauged U B=C := by
  unfold Horizontal gauged
  constructor
  · intro h
    rw [←h,add_sub_cancel_left,←mul_assoc,Units.inv_mul,one_mul]
  intro h
  rw [←h,←mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]

theorem Moves.frame (h:Moves f A)(Q:BoundaryResidue.Frame A e) :
    ∀ᶠ k in atTop,∃T:BoundaryResidue.Frame (f k) e,T.U=Q.U ∧ T.matrix=Q.matrix := by
  let U:=Q.unit.unit
  let val:=fun k=>gauged U ((cover e).apply (f k))
  have ha : gauged U ((cover e).apply A)=Q.B.map inc :=
    (gauged_iff _ _ _).mp Q.equation
  have ht : Moves val (Q.B.map inc) := by
    rw [←ha]
    exact (Moves.const _).mul ((h.apply.mul (Moves.const _)).sub (Moves.const _))
  filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr fun j=>BoundaryDensity.apply_limit (ht i j)] with k hk
  choose c hc hz using hk
  let B:Sq O r := c
  have he : B.map inc=val k := Matrix.ext hc
  have hn : B.map place.residue=Q.matrix := Matrix.ext hz
  have hh : Horizontal ((cover e).apply (f k)) (B.map inc) Q.U := (gauged_iff U _ _).mpr he.symm
  exact ⟨⟨Q.U,Q.unit,B,hn.symm ▸ Q.nil,hh⟩,rfl,hn⟩

end d28gauge

end
end SharpPeriods.BoundaryDense
