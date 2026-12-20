module

public import PeriodBoundaryDualWeights.Monodromy

@[expose] public section

/-!
# Dual boundary tests for accepted geometric realizations
-/

namespace SharpPeriods.BoundaryDualWeights

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Relative monodromy of the dual V-grades
-/

section d23pieces

open BoundaryV BoundaryDual CurveTest.DiscGerm BoundaryLattice SharpPeriods.Lattice
open BoundaryNearby (WG C2 Has)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l:ℕ} {A:Sq K r} (h:Specializable A) (W:Fin (l+1)→Submodule K (Row K r)) (k:Fin l→ℤ)

def Chain := ∀a:ℚ,AdmissibleWeights.Chain (N h a) (WG W a) k
def Piece (a:ℚ) := Has (N h a) (WG W a) k
theorem translates (hc:Chain h W k) (a:ℚ) : Piece h W k a ↔ Piece h W k (a+1) := by
  let f := LinearEquiv.ofBijective (forward h a) (t_iso h a)
  have hw (i:Fin (l+1)) (x) : f x∈induced A (a+1) (W i) ↔ x∈induced A a (W i) := by
    rw [←BoundaryFiltered.coordinate h a (W i)]
    exact ⟨fun ⟨y,hy,he⟩=>(t_iso h a).1 he ▸ hy,fun hv=>⟨x,hv,rfl⟩⟩
  have he (x) : f (N h a x)=(1:ℂ) • N h (a+1) (f x) :=
    (shifts h a x).symm.trans (one_smul _ _).symm
  exact (BoundaryNearby.transport f (hc _) (nilpotent h _) one_ne_zero he hw).2.2.1
theorem entire (hc:Chain h W k) : C2 h W k ↔ ∀a,Piece h W k a := by
  refine ⟨fun hv a=>?_,fun hg b _=>hg b⟩
  have hp : Periodic (Piece h W k) 1 := fun b=>propext (translates h W k hc b).symm
  have he := hp.zsmul (1-⌈a⌉) a
  rw [zsmul_eq_mul,mul_one,Int.cast_sub,Int.cast_one] at he
  rw [←he]
  exact hv _ ⟨by linarith [Int.ceil_lt_add_one a],by linarith [Int.le_ceil a]⟩

theorem arrow (a:ℚ) (x:Gr (dual A) (1-a)) (y:Gr A a) :
    identification h a (N (spec h) (1-a) x) y=(-1:ℂ)*identification h a x (N h a y) := by
  rw [neg_one_mul]
  exact adjoint_N h a y x

theorem reflected (a:ℚ) : WG (A:=dual A) (dualW W) (1-a)=weights (identification h a) (WG W a) := by
  funext i
  change induced (dual A) (1-a) (perp (W i.rev))=ann (identification h a) (induced A a (W i.rev))
  rw [ann,←annihilator h]
  exact (Submodule.comap_map_eq_of_injective (perfect h a).1 _).symm

theorem pieces (a:ℚ) (B:ℤ→Submodule ℂ (Gr A a)) (hb:RelativeMonodromy.Relative (N h a) (WG W a) k B) :
    RelativeMonodromy.Relative (N (spec h) (1-a)) (WG (dualW W) (1-a)) (centers k)
      (filtration (identification h a) B) := by
  rw [reflected h W]
  exact relative (identification h a) _ _ _ (neg_ne_zero.mpr one_ne_zero) (arrow h a) hb

theorem chains (hc:Chain h W k) : Chain (spec h) (dualW W) (centers k) := by
  intro b
  rw [←sub_sub_cancel (1:ℚ) b,reflected h W]
  exact chain (identification h _) _ _ (arrow h _) (hc _)
theorem extend (hc:Chain h W k) (hv:C2 h W k) : C2 (spec h) (dualW W) (centers k) := by
  intro b _
  obtain ⟨B,hB⟩ := (entire h W k hc).mp hv (1-b)
  rw [←sub_sub_cancel (1:ℚ) b]
  exact ⟨_,pieces h W k _ B hB⟩
theorem c2 (hc:Chain h W k) : C2 (spec h) (dualW W) (centers k) ↔ C2 h W k := by
  refine ⟨fun hv=>?_,extend h W k hc⟩
  simpa only [BoundaryDual.twice,W_involution,BoundaryDualWeights.twice] using
    extend (spec h) _ _ (chains h W k hc) hv

end d23pieces

/-!
## Dual boundary tests for accepted geometric realizations
-/

section d23cert

open BoundaryV BoundaryDual CurveTest.DiscGerm BoundaryLattice SharpPeriods.Lattice
open BoundaryNearby (WG C2 Has)
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l:ℕ} {A:Sq K r} (h:Specializable A) (W:Fin (l+1)→Submodule K (Row K r)) (k:Fin l→ℤ)

variable (F:ℤ→Submodule K (Row K r))
structure Result : Prop where
  first : BoundaryPull.Covered (dual A) (dualF F) (dualW W) ↔ BoundaryPull.Covered A F W
  second : C2 (spec h) (dualW W) (centers k) ↔ C2 h W k
  chain : Chain (spec h) (dualW W) (centers k)
  difference : ∀a:ℚ,∀B:ℤ→Submodule ℂ (Gr A a),RelativeMonodromy.Relative (N h a) (WG W a) k B →
    RelativeMonodromy.Relative (N (spec h) (1-a)) (WG (dualW W) (1-a)) (centers k)
      (filtration (identification h a) B)
theorem result (hc:Chain h W k) (hf:BoundaryFlag.Flags F W) : Result h W k F :=
  ⟨BoundaryDual.c1 h F W hf,c2 h W k hc,chains h W k hc,pieces h W k⟩

section Geometric

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)


open BoundaryV (Specializable N Gr induced index)

open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(supplied:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)


include supplied in
theorem realized : Result (BoundaryNearby.regular D J a) (flagW T D J a) (BoundaryNearby.centers T) (flagF T D J a) :=
  result _ _ _ _ (fun b=>(BoundaryNearby.weight_grade T D supplied J a b).1) (BoundaryMixed.all_flags T D J supplied a)

def DualTest := BoundaryPull.Covered (dual (matrix D J a)) (dualF (flagF T D J a)) (dualW (flagW T D J a)) ∧
  C2 (spec (BoundaryNearby.regular D J a)) (dualW (flagW T D J a)) (centers (BoundaryNearby.centers T))

include supplied in
theorem passes : BoundaryNearby.Passes T D J a ↔ DualTest T D J a :=
  and_congr ((BoundaryNearby.freeness T D supplied J a).symm.trans (realized T D supplied J a).first.symm)
    (realized T D supplied J a).second.symm

def Arcs := ∀(J:AlgebraicBundle.Chart D.image.M)(b:ℝ)(γ:CurveTest.Arc J.ring b),DualTest T D J γ.germ
include supplied in
theorem arcs : BoundaryMixed.Both T D ↔ Arcs T D := by
  rw [BoundaryNearby.test T D supplied]
  exact forall_congr' fun J=>forall_congr' fun _=>forall_congr' fun γ=>passes T D supplied J γ.germ

def Claims : Prop :=
  (∀(R M H:Type)[Field R][AddCommGroup M][Module R M][AddCommGroup H][Module R H]
    (f:H≃ₗ[R]Module.Dual R M)(N:Module.End R M)(L:Module.End R H)
    (l:ℕ)(W:Fin (l+1)→Submodule R M)(k:Fin l→ℤ)(B:ℤ→Submodule R M)(t:R),
    t≠0 → (∀y x,f (L y) x=t*f y (N x)) → Relative N W k B → Relative L (weights f W) (centers k) (filtration f B)) ∧
  (∀(r l:ℕ)(A:Sq K r)(supplied:Specializable A)(F:ℤ→Submodule K (Row K r))(W:Fin (l+1)→Submodule K (Row K r))
    (k:Fin l→ℤ),Chain supplied W k → BoundaryFlag.Flags F W → Result supplied W k F) ∧
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    (BoundaryMixed.Both T D ↔ Arcs T D) ∧ ∀(J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K),
      Result (BoundaryNearby.regular D J a) (flagW T D J a) (BoundaryNearby.centers T) (flagF T D J a) ∧
      (BoundaryNearby.Passes T D J a ↔ DualTest T D J a)

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ f _ _ _ W k B _ ht supplied=>relative f W k B ht supplied,
   fun _ _ _ supplied F W k=>result supplied W k F,
   fun _ _ _ _ D _ _ T supplied=>⟨arcs T D supplied,fun J a=>⟨realized T D supplied J a,passes T D supplied J a⟩⟩⟩
end Geometric

end d23cert

end
end SharpPeriods.BoundaryDualWeights
