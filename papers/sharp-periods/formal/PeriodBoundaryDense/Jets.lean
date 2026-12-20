module

public import PeriodBoundaryDense.Stability

@[expose] public section

/-!
# Determination of both disc tests by a finite jet on an integral chart
-/

namespace SharpPeriods.BoundaryDense

open Set Function Filter Topology CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryRegular

set_option autoImplicit false

noncomputable section

/-!
## Finite determinacy of the full limit flags and residue in a common gauge
-/

section d28value

open BoundaryMixed AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)

open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN)
variable (a:J.ring→ₐ[ℂ]K){e:ℕ}[NeZero e]

abbrev NilFrame (e:ℕ)[NeZero e] := BoundaryResidue.Frame (matrix D J a) e

theorem frame : ∃(e:ℕ)(_ : NeZero e),Nonempty (NilFrame D J a e) := by
  obtain ⟨m,hm,L,hL⟩ := BoundaryPull.accessible (BoundaryRegular.affine a (rational D J))
  obtain ⟨U,B,hu,hv,hn,_⟩ := BoundaryPull.normal_frame zero_separate hL
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ⟨m,inferInstance,⟨⟨U,hu,B,hn.nil,hv⟩⟩⟩

include h in
theorem finite : (range T.G).Finite := by
  obtain ⟨a,b,hab⟩ := ends T h
  apply ((((finite_Icc a b).image T.G).insert (T.G b)).insert (T.G a)).subset
  rintro _ ⟨p,rfl⟩
  by_cases ha:a≤p
  · by_cases hb:p≤b
    · exact Or.inr (Or.inr ⟨p,⟨ha,hb⟩,rfl⟩)
    right;left
    exact le_antisymm (decreases T h (le_of_not_ge hb)) (fun x=>by rw [(hab x).2];exact bot_le)
  left
  exact le_antisymm (fun x=>by rw [(hab x).1];exact le_top) (decreases T h (le_of_not_ge ha))

variable (Q:NilFrame D J a e)(b:J.ring→ₐ[ℂ]K)
def Same (Q':NilFrame D J b e) :=
  Q'.U=Q.U ∧ Q'.matrix=Q.matrix ∧
  (∀p,Q'.value (flagF T D J b p)=Q.value (flagF T D J a p)) ∧
  (∀i,Q'.value (flagW T D J b i)=Q.value (flagW T D J a i))

variable [IsDomain J.ring](g:ℕ→(J.ring→ₐ[ℂ]K))
  (ha:∀x,Converges (fun k=>g k x) (a x))
include ha in
theorem central (B:HodgeWeights.Flag P)(hB:HodgeFlags.Step D.image B) :
    ∀ᶠk in atTop,Q.value (generic D.image J (g k) B)=Q.value (generic D.image J a B) := by
  let f:=(cover e).field
  have hp : Approaches (f.comp a).toRingHom (fun k=>(f.comp (g k)).toRingHom) :=
    fun x=>change (e:=e) (ha x)
  have hr := hp.central (sections D.image J B) Q.unit (.of_forall fun k=>rank D J _ _ hB)
  have he (u:J.ring→ₐ[ℂ]K) :
      place.limit (BoundaryFlag.act (right Q.U Q.unit) (generic D.image J (f.comp u) B))=
        Q.value (generic D.image J u B) :=
    congrArg (fun L=>place.limit (BoundaryFlag.act (right Q.U Q.unit) L))
      (BoundaryDensity.change u.toRingHom (cover e) _)
  exact hr.mono fun k hk=>(he _).symm.trans (hk.trans (he _))

include h ha in
theorem stable : ∀ᶠk in atTop,∃Q':NilFrame D J (g k) e,Same T D J a Q (g k) Q' := by
  have hm : Moves (fun k=>matrix D J (g k)) (matrix D J a) :=
    Converges.pull _ _ ha
  let _ : Finite (range T.G) := (finite T D h).to_subtype
  have hg (B:range T.G) : HodgeFlags.Step D.image B.val :=
    B.property.choose_spec ▸ h.filtered.step _
  filter_upwards [hm.frame Q,eventually_all.mpr fun B:range T.G=>central D J a Q g ha B.val (hg B),
      eventually_all.mpr fun i=>central D J a Q g ha _ (weight T h i)] with k hk hF hW
  obtain ⟨V,hv,hn⟩ := hk
  have he (L) : V.value L=Q.value L := by simp only [BoundaryResidue.Frame.value,BoundaryResidue.Frame.field,hv]
  exact ⟨V,hv,hn,fun p=>(he _).trans (hF ⟨_,mem_range_self p⟩),fun i=>(he _).trans (hW i)⟩

end d28value

/-!
## Determination of both disc tests by a finite jet on an integral chart
-/

section d28tests

open BoundaryMixed AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)

open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN)
variable (a:J.ring→ₐ[ℂ]K){e:ℕ}[NeZero e]

variable [IsDomain J.ring](Q:NilFrame D J a e)(b:J.ring→ₐ[ℂ]K)
def Equal := (GoodF T D J a ↔ GoodF T D J b) ∧ (GoodN T D J a ↔ GoodN T D J b)
include h in
theorem preserve (V:NilFrame D J b e)(he:Same T D J a Q b V) : Equal T D J a b := by
  obtain ⟨_,hn,hf,hw⟩ := he
  have ht : Q.Ranks (flagF T D J a) (flagW T D J a) ↔ V.Ranks (flagF T D J b) (flagW T D J b) := by
    unfold BoundaryResidue.Frame.Ranks
    refine forall_congr' fun i=>forall_congr' fun j=>?_
    rw [hf,hw,joint T D h J a b]
  have hc : V.N=Q.N := congrArg Matrix.vecMulLinear hn
  have hv : V.value ∘ flagW T D J b=Q.value ∘ flagW T D J a := funext hw
  constructor
  · exact ((BoundaryNearby.freeness T D h J a).symm.trans (Q.first (all_flags T D J h a))).trans
      (ht.trans ((V.first (all_flags T D J h b)).symm.trans (BoundaryNearby.freeness T D h J b)))
  have h₁ := Q.second (BoundaryNearby.regular D J a) (BoundaryResidue.chain T D h J a Q)
  have h₂ := V.second (BoundaryNearby.regular D J b) (BoundaryResidue.chain T D h J b V)
  rw [hc,hv] at h₂
  exact h₁.trans h₂.symm

def Agreement := (∃V:NilFrame D J b e,Same T D J a Q b V) ∧ Equal T D J a b

include h in
theorem continuous (g:ℕ→(J.ring→ₐ[ℂ]K))(ha:∀x,Converges (fun k=>g k x) (a x)) :
    ∀ᶠk in atTop,Agreement T D J a Q (g k) := by
  filter_upwards [stable T D h J a Q g ha] with k hk
  obtain ⟨V,hV⟩ := hk
  exact ⟨⟨V,hV⟩,preserve T D h J a Q _ V hV⟩

variable {n:ℕ}(π:Poly n→ₐ[ℂ]J.ring)
def Jet (j:ℕ) := ∀i,Small j (b (π (MvPolynomial.X i))-a (π (MvPolynomial.X i)))
include h in
theorem jet (hp:Surjective π) :
    ∃j,∀b,Jet D J a b π j → Agreement T D J a Q b := by
  by_contra hg
  push Not at hg
  choose g hg hh using hg
  have ha := Converges.polynomials π hp (f:=a) (g:=g) (fun i=>Converges.of_order fun j=>hg j i)
  obtain ⟨k,hk⟩ := (continuous T D h J a Q g ha).exists
  exact hh k hk

include h in
theorem outside (q:J.ring)(hq:q≠0) :
    ∃(c:ℝ)(γ:Arc J.ring c),γ.germ q≠0 ∧ Agreement T D J a Q γ.germ := by
  obtain ⟨g,hg,ha⟩ := approximate J.coordinates a q hq
  obtain ⟨j,⟨V,ht⟩,e₁,e₂⟩ := (continuous T D h J a Q g ha).exists
  obtain ⟨c,γ,hg',_⟩ := BoundaryRegular.approximation (g j)
  obtain ⟨t,hn,⟨U,hu⟩,f₁,f₂⟩ := (((hg' q).ne (hg j)).and (continuous T D h J (g j) V _ hg')).exists
  refine ⟨c t,γ t,hn,⟨U,hu.1.trans ht.1,hu.2.1.trans ht.2.1,?_,?_⟩,e₁.trans f₁,e₂.trans f₂⟩
  · exact fun p=>(hu.2.2.1 p).trans (ht.2.2.1 p)
  exact fun i=>(hu.2.2.2 i).trans (ht.2.2.2 i)

end d28tests

end
end SharpPeriods.BoundaryDense
