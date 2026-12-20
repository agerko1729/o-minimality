module

public import PeriodGeometricGlue.Pairings

@[expose] public section

/-!
# Descent of covariant derivatives
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Uniqueness of a covariant derivative from its cycle values
-/

section gCorrect

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
variable [Smooth S.hom] {P : Pair S} {U : Op S} {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}
def Correct (δ : Derv U) (a : Sec P U) (y : Schemes.Point S) (d : Module.Dual ℂ (P.cycles y)) :=
  ∀ {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}, IsOpen O → y ∈ O →
    ApparentPeriods.Flat P O c → ∀ {n : ℕ} (p : Space n → Schemes.Point S) (x v : Space n),
      p x = y → Probe p x → Tangent U p x v δ →
      AnalyticAt ℂ (pair c a ∘ p) x ∧ fderiv ℂ (pair c a ∘ p) x v = d (c y)

variable {δ : Derv U} {a : Sec P U} {y : Schemes.Point S}

theorem Correct.unique {b d : Module.Dual ℂ (P.cycles y)} (hb : Correct δ a y b)
    (hd : Correct δ a y d) (hy : y ∈ Op.locus U) : b = d := by
  obtain ⟨_,p,x,v,e,hp,ht⟩ := direction U y hy δ
  refine LinearMap.ext fun c => ?_
  obtain ⟨O,s,ho,hx,hs,he⟩ := through y c
  rw [← he,← (hb ho hx hs p x v e hp ht).2,← (hd ho hx hs p x v e hp ht).2]

theorem Correct.extend {V : Op S} (k : V ≤ U) {ε : Derv V} (hr : FormalConnection.Related (Op.res U V k) δ ε)
    {b : Module.Dual ℂ (P.cycles y)} (hb : Correct ε (chop k a) y b) (hy : y ∈ Op.locus V) :
    Correct δ a y b := by
  intro O c ho hu hc _ p x v he hp ht
  have hx : p x ∈ Op.locus V := he.symm ▸ hy
  obtain ⟨ha,hd⟩ := hb ho hu hc p x v he hp (ht.prolong hp V k hx hr)
  have h := pair_near (c := c) k a hp hx
  exact ⟨ha.congr h,by rw [← h.fderiv_eq,hd]⟩

theorem Tile.correct (T : Tile P) (V : Region S) (h : V.U.val ≤ T.O) (δ : Derv V.U)
    (a : Sec P V.U) (hy : y ∈ Op.locus V.U) :
    Correct δ a y (field (T.diff V h δ a) y) := by
  intro O c ho hu hc _ p x v he hp ht
  subst y
  exact T.law V h ho hc hp hu hy δ ht a

theorem Local.at (h : Local P) {z : S.left} (hz : z ∈ U.val) :
    ∃ (T : Tile P) (V : Region S), z ∈ V.U.val ∧ V.U.val ≤ T.O ∧ V.U ≤ U := by
  obtain ⟨T,hT⟩ := Local.cover P h z
  obtain ⟨V,hv,hi⟩ := Region.near (show z ∈ T.O ⊓ U.val from ⟨hT,hz⟩)
  exact ⟨T,V,hv,hi.trans inf_le_left,hi.trans inf_le_right⟩

end gCorrect

/-!
## Descent of covariant derivatives
-/

section gDerive

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open SharpLN.LN RationalEtale
variable {S : Schemes.Space} {n : ℕ} {p : Space n → Schemes.Point S} {x v : Space n}
variable [Smooth S.hom] {P : Pair S} {U : Op S} {O : Set (Schemes.Point S)} {c : ApparentPeriods.Cycles P}
variable (h : Local P) (δ : Derv U) (a : Sec P U)

include h in
theorem exists_derivative : ∃ b : Sec P U, ∀ y ∈ Op.locus U, Correct δ a y (field b y) := by
  have he (y : Schemes.Point S) (hy : y ∈ Op.locus U) : ∃ b, Correct δ a y b := by
    obtain ⟨T,V,hv,hi,hj⟩ := h.at hy
    exact ⟨_,Correct.extend hj (Op.related _ _ _ δ) (T.correct V hi _ _ hv) hv⟩
  let s : Section P := fun y => if hy : y ∈ Op.locus U then (he y hy).choose else 0
  have hu (y : Schemes.Point S) (hy : y ∈ Op.locus U) : Correct δ a y (s y) := by
    rw [show s y = (he y hy).choose from dite_eq_left hy]
    exact (he y hy).choose_spec
  have hs : s ∈ sections P U.val := by
    refine ⟨fun T W i j => T.patch j (fun z hz => ?_),fun y hy => dite_eq_right hy⟩
    obtain ⟨V,hv,hk⟩ := Region.near hz
    have k : V.U ≤ U := hk.trans i
    let b := T.diff V (hk.trans j) (Op.prolong U V.U k δ) (chop k a)
    refine ⟨V.U.val,hv,hk,_,(T.rep (hk.trans j) b).congr fun y hy => ?_⟩
    exact Correct.unique (hu y (k hy)) (Correct.extend k (Op.related _ _ _ δ) (T.correct V _ _ _ hy) hy) (k hy)
  exact ⟨⟨s,hs⟩,hu⟩

def derive : Sec P U := (exists_derivative h δ a).choose

theorem correct (y : Schemes.Point S) (hy : y ∈ Op.locus U) :
    Correct δ a y (field (derive h δ a) y) := (exists_derivative h δ a).choose_spec y hy

theorem derives {V : Op S} (k : V ≤ U) {ε : Derv V} (hr : FormalConnection.Related (Op.res U V k) δ ε) :
    chop k (derive h δ a) = derive h ε (chop k a) := by
  refine field_ext fun y hy => ?_
  rw [field_cut _ _ hy]
  exact Correct.unique (correct h δ a y (k hy)) (Correct.extend k hr (correct h ε _ y hy) hy) (k hy)

theorem derived (T : Tile P) (V : Region S) (i : V.U.val ≤ T.O) (D : Derv V.U) (s : Sec P V.U) :
    derive h D s = T.diff V i D s :=
  field_ext fun y hy => Correct.unique (correct h D s y hy) (T.correct V i D s hy) hy

end gDerive

end
end SharpPeriods.GeometricGlue
