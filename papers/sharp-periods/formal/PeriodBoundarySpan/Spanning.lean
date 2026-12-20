module

public import PeriodBoundarySpan.Fibers

@[expose] public section

/-!
# Jointly generating admissible pairs on one meromorphic disc
-/

namespace SharpPeriods.BoundarySpan

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## A sufficient spanning condition for preservation of graded freeness
-/

section d48span

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
open RelativeBetti.Monodromy (exponent positive)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)
  {l:ι→ℕ}{k:ι→ℕ→ℤ}{m:ℕ}{a:ℕ→ℤ}
  (T:∀i,MixedFlags.System (A i) (l i) (k i))(Y:MixedFlags.System Q m a)
  {d:ι→ℤ}{s:ℤ}(D:∀i,PerversePeriods.Realization (A i) (d i))(E:PerversePeriods.Realization Q s)

structure Spans:Prop where
  onto: (⨆i,(f i).sub ⊤)=⊤
  compare:∀j p,Y.G p≤Y.W j ∨ Y.W j≤Y.G p ∨
    ∀i,∃n q,(f i).sub ((T i).G q)≤Y.G p ∧ (f i).sub ((T i).W n)≤Y.W j ∧ (T i).G q⊔(T i).W n=⊤

variable (h:Spans f T Y)(g:∀i,MixedFlags.Accepted (T i) (D i))(b:MixedFlags.Accepted Y E)

include h g b
theorem free {c:ℝ}(u:∀i,Frame (D i) c)(v:Frame E c)
    (hm:∀i,BoundaryProjection.Map.Relates (u i) v){e:ℕ}{he:0<e}
    (U:∀i,(u i).Chart he {0})(B:v.Chart he {0})
    (ht:∀i,(u i).Free (T i) (U i)):v.Free Y B:=by
  refine (BoundaryMixed.rank_iff _ _ _ _ _ b).mpr (fun j p=>?_ )
  let hr:=b.filtered.step p
  let hs:=BoundaryMixed.weight Y b j
  refine (BoundaryProjection.stable_iff (BoundaryMixed.realizes_frame E _ _ B hr)
    (BoundaryMixed.realizes_frame E _ _ B hs)).mpr ?_
  change place.limit (formal v B _) ⊔ place.limit (formal v B _)=place.limit (formal v B _ ⊔ formal v B _)
  rcases h.compare j p with t|t|t
  · have e':=order v B hr hs t
    rw [sup_eq_right.mpr e',sup_eq_right.mpr (BoundaryProjection.limit_mono e')]
  · have e':=order v B hs hr t
    rw [sup_eq_left.mpr e',sup_eq_left.mpr (BoundaryProjection.limit_mono e')]
  refine le_antisymm (sup_le (BoundaryProjection.limit_mono le_sup_left)
    (BoundaryProjection.limit_mono le_sup_right)) (le_top.trans ?_)
  obtain ⟨z,hz⟩:=Filter.Eventually.exists (p:=fun z=>z∈BoundaryDisc.puncture (c/e)) BoundaryDisc.near
  have eqn:⊤=⨆i,v.Actual B ((f i).sub ⊤) z:=by rw [←joint,h.onto,full _ _ hz]
  rw [eqn]
  apply iSup_le
  intro i
  obtain ⟨n,q,h₁,h₂,h₃⟩:=t i
  obtain ⟨α,ha,_⟩:=(f i).identify (u i) v (hm i)
  rw [reached _ _ (U i) B (f i) ha hz]
  exact ranges _ _ (U i) B (f i) ha ((g i).filtered.step q) (BoundaryMixed.weight _ (g i) n) hr hs
    h₁ h₂ h₃ ((BoundaryMixed.rank_iff _ _ _ _ _ (g i)).mp (ht i) n q)

end d48span

/-!
## Jointly generating admissible pairs on one meromorphic disc
-/

section d48disc

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
open RelativeBetti.Monodromy (exponent positive)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)
  {l:ι→ℕ}{k:ι→ℕ→ℤ}{m:ℕ}{a:ℕ→ℤ}
  (T:∀i,MixedFlags.System (A i) (l i) (k i))(Y:MixedFlags.System Q m a)
  {d:ι→ℤ}{s:ℤ}(D:∀i,PerversePeriods.Realization (A i) (d i))(E:PerversePeriods.Realization Q s)

variable [Fintype ι](h:Spans f T Y)(g:∀i,MixedFlags.Accepted (T i) (D i))(b:MixedFlags.Accepted Y E)

include h g b
theorem disc {c:ℝ}(w:C(punctured c,Point S))(hw:Meromorphic w)
    (hj:∀i,BoundaryMixed.C1 (T i) (D i) w):BoundaryMixed.C1 Y E w:=by
  have hl:∀ᶠr in atBot,∀i,∃u:Frame (D i) r,Align u w:=Filter.eventually_all.mpr (fun _=>frames _ hw)
  obtain ⟨r,⟨v,hv⟩,hp⟩:=((frames (D:=E) w hw).and hl).exists
  choose u hu using hp
  let e:=exponent v.r*∏i,exponent (u i).r
  have he:0<e:=mul_pos (positive _) (Finset.prod_pos fun _ _=>positive _)
  let B:=(multiples v he (dvd_mul_right _ _)).some
  have hd (i):exponent (u i).r∣e:=(Finset.dvd_prod_of_mem (fun j=>exponent (u j).r) (Finset.mem_univ i)).trans
    (dvd_mul_left _ _)
  let U:=fun i=>(multiples (u i) he (hd i)).some
  have hx:=free f T Y D E h g b u v (fun i=>aligned (u i) v w (hu i) hv) U B
    (fun i=>(BoundaryMixed.unipotent (T i) (D i) _ _ (g i) (U i)).mp (hj i _ _ (hu i).1))
  exact (BoundaryInvariance.local_test Y b b _ _ w hv.1).mpr ((BoundaryMixed.unipotent Y E _ _ b B).mpr hx)

theorem all (ht:∀i,BoundaryMixed.MeromorphicTest (T i) (D i)):BoundaryMixed.MeromorphicTest Y E:=
  fun _ w hw=>disc f T Y D E h g b w hw (fun i=>ht i _ w hw)

end d48disc

end
end SharpPeriods.BoundarySpan
