module

public import PeriodAdmissibleBetti.Disc
public import PeriodBoundaryDensity.Theorem
public import PeriodMixedLanguage.Recover

@[expose] public section

/-!
# Exhaustive filtrations over the field of meromorphic germs
-/

namespace SharpPeriods.BoundaryMixed

open Set Function Filter Topology CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Bounds and exhaustiveness from the induced polarizable grades
-/

section d8flag

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
variable (T : MixedFlags.System P l k) {A : PerversePeriods.Realization P d} (h : MixedFlags.Accepted T A)
abbrev weights := (MixedFlags.betti T.W T.G T.a).W
include T in
theorem centers_mono : Monotone (fun i:Fin l=>k i.val) := by
  have hi (b : ℕ) : ∀a≤b,b<l → k a≤k b := by
    induction b with
    | zero => intro a ha _;rw [Nat.eq_zero_of_le_zero ha]
    | succ b ih =>
      intro a ha hb
      rcases eq_or_lt_of_le ha with rfl|he
      · exact le_rfl
      exact (ih a (by omega) (by omega)).trans (T.increasing b hb).le
  exact fun a b he=>hi b.val a.val he b.isLt

include h
theorem admissibleWeights : AdmissibleBetti.Weights (weights T) (fun i:Fin l=>k i.val) :=
  ⟨T.graded.first,T.graded.last,fun x=>Fin.monotone_iff_le_succ.mpr (fun i=>h.rising i x),
    centers_mono T,h.parallel,T.rational.rational⟩

theorem decreases : Antitone T.G := antitone_int_of_succ_le h.filtered.decreasing

theorem bottom (x : Schemes.Point S) {p : ℤ} (hp : ∀i,T.a i+T.n i+1≤p) : T.G p x=⊥ := by
  have hw (i : Fin (l+1)) : T.W i x ⊓ T.G p x ≤ ⊥ := by
    induction i using Fin.induction with
    | zero => rw [show T.W 0 x=⊥ from T.graded.first x,bot_inf_eq]
    | succ i ih =>
      intro v hv
      let u : (MixedFlags.betti T.W T.G T.a).high x i := ⟨v,hv.1⟩
      have he := (MixedFlags.quotient_step T.graded (decreases T h) x i p u).mp
        ((le_sup_right : T.W i.succ x ⊓ T.G p x ≤ MixedFlags.preimage T.W T.G i p x) hv)
      rw [show MixedStrictness.level (T.n i) (T.a i) p = T.n i+1 by
            have := hp i;unfold MixedStrictness.level;omega,
        MixedStrictness.tail_last,Submodule.mem_bot,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
      exact ih ⟨he,hv.2⟩
  simpa only [show T.W (Fin.last l) x=⊤ from T.graded.last x,top_inf_eq,le_bot_iff] using hw (Fin.last l)

theorem top (x : Schemes.Point S) {p : ℤ} (hp : ∀i,p≤T.a i) : T.G p x=⊤ := by
  have hw (i : Fin (l+1)) : T.W i x ≤ T.G p x := by
    induction i using Fin.induction with
    | zero => rw [show T.W 0 x=⊥ from T.graded.first x];exact bot_le
    | succ i ih =>
      intro v hv
      let u : (MixedFlags.betti T.W T.G T.a).high x i := ⟨v,hv⟩
      have he := MixedFlags.quotient_step T.graded (decreases T h) x i p u
      rw [show MixedStrictness.level (T.n i) (T.a i) p = 0 by
            have := hp i;unfold MixedStrictness.level;omega,MixedStrictness.tail_first] at he
      exact (sup_le ih inf_le_right) (he.mpr Submodule.mem_top)
  simpa only [show T.W (Fin.last l) x=⊤ from T.graded.last x,top_le_iff] using hw (Fin.last l)

theorem ends : ∃a b:ℤ,∀x,T.G a x=⊤ ∧ T.G b x=⊥ := by
  obtain ⟨a,ha⟩ := (finite_range T.a).bddBelow
  obtain ⟨b,hb⟩ := (finite_range (fun i=>T.a i+T.n i+1)).bddAbove
  exact ⟨a,b,fun x=>⟨top T h x (fun i=>ha (mem_range_self i)),bottom T h x (fun i=>hb (mem_range_self i))⟩⟩

theorem weight (i : Fin (l+1)) : HodgeFlags.Step A.image (T.W i) := by
  obtain ⟨Y,hy,_⟩ := (HodgeWeights.correspondence A _ (fun x=>T.rational.rational x i)).mp (h.parallel i)
  exact (HodgeFlags.criterion _ _).mpr ⟨Y,hy⟩

end d8flag

/-!
## Chart modules and the actual fibers of a generated Betti flag
-/

section d8section

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
variable (D : Image P) (C : Chart D.M) (q : C.ring →ₐ[ℂ] ℂ)
abbrev atPoint := Op.point C.U q
abbrev read := (MixedFlags.basis D C (Op.mem C.U q)).equivFun

def sections (B : Flag P) : Modules C.ring C.r :=
  (MixedFlags.sections D B C.U.val).map C.frame.equivFun.toLinearMap
abbrev generic (a : C.ring →ₐ[ℂ] K) (B : Flag P) := fiber a.toRingHom (sections D C B)
abbrev atFiber (B : Flag P) := (B (atPoint D C q)).map (read D C q).toLinearMap

theorem evaluated (s : C.sections) :
    read D C q (MixedFlags.read D _ (Op.mem C.U q) s) = BoundaryFlag.rows q.toRingHom C.r (C.frame.equivFun s) := by
  let x := Op.point C.U q
  have e (a : C.ring) : MixedStalks.scalar x (Op.mem C.U q) a=q a := by
    change Stalk.char _ (Stalk.scalar _ _ a) = _
    rw [Stalk.char_germ x C.U,Op.value_eq _ _ (Op.mem C.U q),Op.char_point]
  funext j
  rw [MixedFlags.value D (U:=C.U.val) (Op.mem C.U q) s]
  change ((HodgeBundles.Map.Frame.basis x C.basis (Op.mem C.U q)).map (D.identify.toDR x).symm).equivFun
    ((D.identify.toDR x).symm (HodgeComparison.sectionValue s x)) j=_
  simp only [Module.Basis.equivFun_apply,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  exact (HodgeFlags.coefficients C le_rfl (Op.mem C.U q) s j).trans (e _)

theorem fibers {B : Flag P} (h : MixedFlags.Generated D B) :
    values q.toRingHom (sections D C B)=atFiber D C q B := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨_,(MixedFlags.mem D B).mp hs _ (Op.mem C.U q),evaluated D C q s⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨s,hs,he⟩ := h _ C.U (Op.mem C.U q) v hv
  exact Submodule.subset_span ⟨_,⟨s,hs,rfl⟩,(evaluated D C q s).symm.trans (congrArg _ he)⟩

theorem realizes (G : Germ C.ring) {B : Flag P} (h : HodgeFlags.Step D B) :
    Realizes (generic D C G.germ B) (fun z=>atFiber D C (G.point z) B) := by
  have : IsNoetherianRing C.ring := Algebra.FiniteType.isNoetherianRing ℂ C.ring
  exact (BoundaryDensity.realizes G _ (IsNoetherian.noetherian _)).congr
    (.of_forall fun z=>fibers D C (G.point z) (MixedFlags.generated D B h))

variable {c : ℝ} {f : C(RelativeBetti.Monodromy.punctured c,Schemes.Point S)}
open RelativeBetti.DiscMonodromy in
theorem chart (h : Meromorphic f) : ∃(J:Chart D.M) (G:Germ J.ring),Near f J.U G := by
  obtain ⟨U,A,h⟩ := h
  let p := FieldPoint.ofMap U A.germ
  have hp : p.center ∈ U.val := FieldPoint.from_mem U A.germ
  obtain ⟨J,hV,hU⟩ := shrink D.M U.val p.center hp
  obtain ⟨B,hB⟩ := models (p.onRing J.U hV)
  have he : A.point =ᶠ[𝓝[≠] (0:ℂ)] (fun z => (B.point z).comp (Op.res U J.U hU)) := by
    refine RelativeBetti.Monodromy.joint fun r => ?_
    have hh : B.germ (Op.res U J.U hU r) = A.germ r := by
      rw [hB,p.on_res U hp]
      exact DFunLike.congr_fun (FieldPoint.on_from U A.germ) r
    exact (A.germ_rep r).eq (B.germ_rep _) hh.symm
  refine ⟨J,B,?_⟩
  filter_upwards [h,he] with z hz ht h'
  rw [hz h',ht,Op.point_res]

end d8section

/-!
## Exhaustive filtrations over the field of meromorphic germs
-/

section d8rank

open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
open HodgeWeights (Flag)
open CurveTest.DiscGerm (O K)
open BoundaryLattice (Sq place connection)
open BoundaryDensity (Modules fiber values)
open BoundarySpaces (Sub Family Realizes)
open RelativeBetti.DiscMonodromy (Germ)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
variable (T : MixedFlags.System P l k) (A : PerversePeriods.Realization P d)
variable (C : Chart A.image.M)
abbrev F := sections A.image C ∘ T.G
abbrev W := sections A.image C ∘ T.W
abbrev flagF (a : C.ring →ₐ[ℂ] K) := fiber a.toRingHom ∘ F T A C
abbrev flagW (a : C.ring →ₐ[ℂ] K) := fiber a.toRingHom ∘ W T A C
abbrev matrix (a : C.ring →ₐ[ℂ] K) := BoundaryLattice.pull C.t (C.matrix A.image.F) a

variable (h : MixedFlags.Accepted T A)
include h
theorem all_flags (a : C.ring →ₐ[ℂ] K) : BoundaryDensity.Flagged (F T A C) (W T A C) a.toRingHom := by
  obtain ⟨G,rfl⟩ := RelativeBetti.DiscMonodromy.models a
  obtain ⟨lo,hi,e⟩ := ends T h
  apply Realizes.flags (fun p=>realizes _ C G (h.filtered.step p)) (fun i=>realizes _ C G (weight T h i))
    (lo:=lo) (hi:=hi)
  refine .of_forall fun z=>?_
  let x := atPoint A.image C (G.point z)
  let u := read A.image C (G.point z)
  have a : Monotone (fun i=>T.W i x) := (admissibleWeights T h).increases x
  refine ⟨fun _ _ he=>Submodule.map_mono (decreases T h he x),fun _ _ he=>Submodule.map_mono (a he),?_⟩
  have hm : Submodule.map u.toLinearMap ⊤ = ⊤ := by rw [Submodule.map_top,LinearMap.range_eq_top.mpr u.surjective]
  have hb := Submodule.map_bot u.toLinearMap
  let g := Submodule.map u.toLinearMap
  exact ⟨(congrArg g (e x).1).trans hm,(congrArg g (e x).2).trans hb,
    (congrArg g (T.graded.first x)).trans hb,(congrArg g (T.graded.last x)).trans hm⟩

end d8rank

end
end SharpPeriods.BoundaryMixed
