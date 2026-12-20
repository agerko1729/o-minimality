module

public import PeriodGeometricGlue.Sheaf

@[expose] public section

/-!
# Bases of the descended sheaf
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P} {U V : S.left.Opens} {x : Schemes.Point S}
def field (s : Γ(sheaf P,U)) : Section P := (show sections P U from s).val

theorem field_ext {s t : Γ(sheaf P,U)} (h : ∀ x, Schemes.origin x ∈ U → field s x = field t x) : s = t :=
  ext h

theorem field_cut (h : V ≤ U) (s : Γ(sheaf P,U)) (hx : Schemes.origin x ∈ V) :
    field (Stalk.cut _ h s) x = field s x := restrict_eq h s hx

namespace Tile
variable (T : Tile P) (h : U ≤ T.O)

def write : T.Vec U →ₗ[Γ(S.left,U)] Γ(sheaf P,U) where
  toFun a := ⟨T.read a,T.regular h a⟩
  map_add' a b := ext fun x hx => ((T.self a).add (T.self b) x hx).symm
  map_smul' c a := ext fun x hx => ((T.self a).scale c x hx).symm

theorem write_bijective : Bijective (T.write h) := by
  constructor
  · intro a b he
    have hh : T.Rep (field (T.write h b)) a := by rw [← he]; exact T.self a
    exact hh.unique (T.self b) h
  · intro s
    obtain ⟨a,ha⟩ := (show sections P U from s).prop.1 T U le_rfl h
    exact ⟨a,field_ext (fun x hx => (ha x hx).symm)⟩

def coeff := (LinearEquiv.ofBijective (T.write h) (T.write_bijective h)).symm

theorem rep (s : Γ(sheaf P,U)) : T.Rep (field s) (T.coeff h s) := by
  intro x _
  exact congrArg (fun v => field v x) ((T.coeff h).symm_apply_apply s).symm

theorem coeff_cut (k : V ≤ U) (s : Γ(sheaf P,U)) :
    T.coeff (k.trans h) (Stalk.cut _ k s) = T.cut k (T.coeff h s) :=
  (T.rep _ _).unique (((T.rep h s).restrict k).congr (fun _ hx => field_cut k s hx)) (k.trans h)

def frame : Module.Basis (Fin T.r) Γ(S.left,U) Γ(sheaf P,U) :=
  (Pi.basisFun Γ(S.left,U) (Fin T.r)).map (T.coeff h).symm

theorem frame_repr (s : Γ(sheaf P,U)) (i) : (T.frame h).repr s i = T.coeff h s i := by
  simp [frame]

theorem frame_coeff (i : Fin T.r) : T.coeff h (T.frame h i) = Pi.single i 1 := by
  simp [frame,Pi.basisFun_apply]

def basis : Frame.Basis (sheaf P) T.O where
  r := T.r
  frame := T.frame
  res h k i := by
    apply (T.coeff (k.trans h)).injective
    change T.coeff _ (Stalk.cut _ k (T.frame h i)) = _
    rw [T.coeff_cut h,T.frame_coeff,T.frame_coeff]
    funext j
    by_cases e : j = i <;> simp [cut,e]

theorem field_frame (i : Fin T.r) (hx : Schemes.origin x ∈ U) (c : P.cycles x) :
    field (T.frame h i) x c = T.coord x c i := by
  rw [(T.rep h _).eq hx,T.frame_coeff]
  simp only [Pi.single_apply,at_eq hx,apply_ite,map_one,map_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end Tile

end
end SharpPeriods.GeometricGlue
