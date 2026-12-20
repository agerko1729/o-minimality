module

public import PeriodBoundaryDisc.Theorem
public import PeriodBoundaryLattice.Connection

@[expose] public section

/-!
# The actual logarithmic equation in the canonical meromorphic frame
-/

namespace SharpPeriods.BoundaryLattice

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm

set_option autoImplicit false

noncomputable section

/-!
## Horizontal maps on normalized lattices and their special fibers
-/

section d3hom

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}

theorem map_regular {U : Rect K r s}
    (h : (standard r).map (U.vecMulLinear.restrictScalars O) ≤ standard s) :
    ∃ V : Rect O r s, V.map inc=U := by
  have hh (i : Fin r) : U.row i∈standard s := by
    have he : embed r (Pi.single i 1) = Pi.single i 1 := by
      ext j;change inc _ = _;simp [Pi.single_apply]
    have hx := h (Submodule.mem_map_of_mem (f:=U.vecMulLinear.restrictScalars O)
      (show embed r (Pi.single i 1)∈standard r from ⟨_,rfl⟩))
    change embed r _ ᵥ* U ∈ standard s at hx
    rwa [he,single_vecMul,one_smul] at hx
  choose V hV using hh
  exact ⟨V,Matrix.ext (fun i j => congrFun (hV i) j)⟩

variable {H : Sq O r} {L : Sq O s} {S : Set ℚ}
  (hh : Labels S (H.map origin)) (hl : Labels S (L.map origin)) (hs : Separate S)
  {V : Rect O r s} {U : Rect K r s}

theorem Horizontal.residue (h : Horizontal (H.map inc) (L.map inc) (V.map inc)) :
    V.map origin * L.map origin = H.map origin * V.map origin := by
  have he : (Matrix.of (fun i j=>X*(derivative 0).op (V i j)) + V*L) = H*V := by
    refine Matrix.ext fun i j => ?_
    apply IsFractionRing.injective O K
    have ht := congrArg (fun U : Rect K r s => U i j) h
    change inc _ = inc _
    rw [Matrix.add_apply,map_add,Matrix.of_apply,map_mul,←differential_inc]
    change euler.op (inc _) + (V*L).map inc i j = (H*V).map inc i j
    rw [Matrix.map_mul,Matrix.map_mul]
    exact ht
  rw [←Matrix.map_mul,←Matrix.map_mul,←he]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.of_apply,map_add,map_mul,show origin X=0 from rfl,zero_mul,zero_add]

include hh hl hs
theorem extension (h : Horizontal (H.map inc) (L.map inc) U) :
    ∃ V : Rect O r s, V.map inc=U ∧ V.map origin * L.map origin = H.map origin * V.map origin := by
  have he := ((normal_iff H _).mpr hh).morphism (f:=U.vecMulLinear.restrictScalars O)
    ((normal_iff L _).mpr hl) hs (Nearby.punctured prime.ne_zero).1 rfl h.commutes
  obtain ⟨V,rfl⟩ := map_regular he
  exact ⟨_,rfl,h.residue⟩

theorem vanish (h : Horizontal (H.map inc) (L.map inc) (V.map inc)) (h0 : V.map origin=0) : V=0 := by
  let f := (V.map inc).vecMulLinear.restrictScalars O
  have hf : (standard r).map f ≤ lower (standard s) X := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    change embed r x ᵥ* V.map inc ∈ _
    rw [←embed_vec,reduced,red_vec,h0,vecMul_zero]
  have hz := ((normal_iff H _).mpr hh).faithful (f:=f)
    ((normal_iff L _).mpr hl) hs (Nearby.punctured prime.ne_zero).1 prime.not_isUnit rfl h.commutes hf
  refine Matrix.ext fun i j => ?_
  have he : Pi.single i 1 ᵥ* V.map inc=0 := DFunLike.congr_fun hz (Pi.single i 1)
  rw [single_vecMul,one_smul] at he
  exact IsFractionRing.to_map_eq_zero_iff.mp (congrFun he j)

theorem determined {W : Rect O r s} (h : Horizontal (H.map inc) (L.map inc) (V.map inc))
    (g : Horizontal (H.map inc) (L.map inc) (W.map inc)) (h0 : V.map origin=W.map origin) : V=W := by
  apply sub_eq_zero.mp
  apply vanish hh hl hs
  · unfold Horizontal
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_sub _ (map_sub _),Matrix.sub_mul,Matrix.mul_sub,←h,←g]
    abel
  rw [Matrix.map_sub _ (map_sub _),h0,sub_self]

omit hh hl hs in
theorem flat_constant {B : Sq ℂ r} {C : Sq ℂ s} {Z : Rect ℂ r s} (h : Z*C=B*Z) :
    Horizontal (fixed B) (fixed C) (fixed Z) := by
  have he : (fixed Z).map euler.op=0 := Matrix.ext fun _ _=>euler_const _
  rw [Horizontal,he,zero_add]
  simp only [fixed,regular,←Matrix.map_mul,h]

omit hh hl in
theorem constant_maps {B : Sq ℂ r} {C : Sq ℂ s} (hb : Labels S B) (hc : Labels S C)
    (h : Horizontal (fixed B) (fixed C) U) : ∃ Z : Rect ℂ r s, Z*C=B*Z ∧ fixed Z=U := by
  obtain ⟨V,he,hv⟩ := extension (H:=regular B) (L:=regular C) hb hc hs h
  let Z := V.map origin
  have hz : Z*C=B*Z := hv
  have hw := determined (H:=regular B) (L:=regular C) (V:=V) (W:=regular Z)
    hb hc hs (he.symm ▸ h) (flat_constant hz) rfl
  exact ⟨Z,hz,by rw [fixed,←hw,he]⟩

end d3hom

/-!
## Meromorphic matrices as matrices over the field of convergent germs
-/

section d3matrix

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}

abbrev Matches (U : Sq K r) (F : ℂ → Sq ℂ r) := RepMat (RingHom.id K) U F
namespace Matches
variable {U V : Sq K r} {F G : ℂ → Sq ℂ r}

theorem const (B : Sq ℂ r) : Matches (fixed B) (fun _=>B) := fun _ _=>Rep.const _

theorem exists_of (h : ∀ i j, MeromorphicAt (fun z=>F z i j) 0) : ∃ U,Matches U F := by
  choose u hu using fun i j=>represent (h i j)
  exact ⟨u,hu⟩

theorem agrees (h : Matches U F) (g : Matches V G) (he : F=ᶠ[𝓝[≠] 0] G) : U=V :=
  Matrix.ext fun i j => ((h i j).congr (he.mono fun _ hx=>congrArg (fun M : Sq ℂ r=>M i j) hx)).unique (g i j)

theorem det (h : Matches U F) : Rep U.det (fun z=>(F z).det) := by
  let T : Sq (ℂ → ℂ) r := fun i j z=>F z i j
  have hd : T.det = fun z=>(F z).det := funext fun z => (Pi.evalRingHom (fun _ : ℂ => ℂ) z).map_det T
  have he : read.mapMatrix U = DiscGerm.trace.mapMatrix T := Matrix.ext fun i j=>h i j
  rw [Rep,←hd,RingHom.map_det,RingHom.map_det,he]

theorem unit_of (h : Matches U F) (hu : ∀ᶠ z in 𝓝[≠] 0,IsUnit (F z)) : IsUnit U := by
  apply (Matrix.isUnit_iff_isUnit_det U).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hz
  obtain ⟨z,hz,he⟩ := (hu.and (h.det.eq Rep.zero hz)).exists
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hz).ne_zero he

theorem inv (h : Matches U F) (hu : IsUnit U) : Matches U⁻¹ (fun z=>(F z)⁻¹) := by
  have hm := lift_rep (RingHom.id K) U⁻¹
  have he := (hm.mul h).observe RepMat.one (Matrix.nonsing_inv_mul U ((isUnit_iff_isUnit_det _).mp hu))
  intro i j
  apply (hm i j).congr
  filter_upwards [he,h.unit hu] with z hz ht
  change liftMat _ _ z * F z = 1 at hz
  have hh := congrArg (· * (F z)⁻¹) hz
  rw [mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ht),mul_one,one_mul] at hh
  rw [hh]

theorem deriv (h : Matches U F) :
    Matches (U.map euler.op) (fun z=>z • Matrix.of (fun i j=>_root_.deriv (fun w=>F w i j) z)) :=
  fun i j=>(h i j).logarithmic

end Matches

end d3matrix

/-!
## The actual logarithmic equation in the canonical meromorphic frame
-/

section d3chart

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
open Exponential
variable {A : ℂ → Sq ℂ r} {c : ℝ} {F : Disc.LogSolution A c}
  {B : Sq ℂ r} {U T : Sq K r} {S : Set ℚ}

/-- The frame is single-valued with the indicated normalized constant residue. -/
structure Chart (F : Disc.LogSolution A c) (S : Set ℚ) where
  B : Sq ℂ r
  labels : Labels S B
  deck : BoundaryDisc.power B turn = F.M
  U : Sq K r
  rep : Matches U (BoundaryDisc.frame F B)

theorem chart (h : BoundaryDisc.Canonical F B) : ∃ Q : Chart F {0},Q.B = B := by
  obtain ⟨U,hU⟩ := Matches.exists_of h.2
  exact ⟨⟨B,nil_labels h.1.1,h.1.2,U,hU⟩,rfl⟩

namespace Chart
variable (Q : Chart F S)

theorem unit : IsUnit Q.U := by
  apply Q.rep.unit_of
  filter_upwards [BoundaryDisc.near (c:=c)] with z hz
  exact BoundaryDisc.invertible F Q.B hz

theorem equation (hA : Matches T A) : Horizontal T (fixed Q.B) Q.U := by
  apply Matches.agrees (Q.rep.deriv.add (Q.rep.mul (Matches.const Q.B))) (hA.mul Q.rep)
  filter_upwards [BoundaryDisc.near (c:=c)] with z hz
  ext i j
  change z * deriv (fun x=>BoundaryDisc.frame F Q.B x i j) z + _ = _
  rw [(BoundaryDisc.frame_deriv F Q.B Q.deck hz i j).deriv,mul_div_cancel₀ _ hz.1,Matrix.sub_apply,sub_add_cancel]

def lattice := domain Q.U
def gauge := right Q.U Q.unit
def frame := coordinates Q.U Q.unit

theorem normal (ha : Matches T A) : Normal (connection T) S Q.lattice :=
  domain_normal (H:=regular Q.B) Q.unit (Q.equation ha) Q.labels

theorem unique (hs : Separate S) (ha : Matches T A) (P : Submodule O (Row K r)) :
    Normal (connection T) S P ↔ P=Q.lattice :=
  normalized (H:=regular Q.B) Q.unit (Q.equation ha) Q.labels hs P

theorem rule (ha : Matches T A) (x : Row O r) :
    (connection T).op (Q.frame x).val = (Q.frame (action (regular Q.B) x)).val ∧
    red r (action (regular Q.B) x) = red r x ᵥ* Q.B :=
  ⟨lift_rule (H:=regular Q.B) Q.unit (Q.equation ha) x,reduces _ x⟩

theorem transport {A' : ℂ → Sq ℂ s} {c' : ℝ} {F' : Disc.LogSolution A' c'}
    (W : Chart F' S) {T' : Sq K s} {V : Rect K r s}
    (hs : Separate S) (ha : Matches T A) (hb : Matches T' A') (hv : Horizontal T T' V) :
    ∃ Z : Rect ℂ r s, Z*W.B=Q.B*Z ∧ V*W.U=Q.U*fixed Z := by
  obtain ⟨Z,hZ,he⟩ := constant_maps hs Q.labels W.labels
    (((Q.equation ha).inv Q.unit).mul (hv.mul (W.equation hb)))
  refine ⟨Z,hZ,?_⟩
  rw [he,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp Q.unit),Matrix.one_mul]

end Chart

end d3chart

end
end SharpPeriods.BoundaryLattice
