module

public import PeriodDelignePolarizedSum

@[expose] public section

/-! # Opposition and functoriality on weight quotients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductGrades
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))

open DeligneMixedProduct (Exact project mixed maps)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DelignePolarizedSum (Ready Preserves)
variable {U} {M:Mixed L} (a:Effective M) (n:ℕ)
include a in
theorem ready : Ready (M.gr_full n) n (M.grF n) where
  opposed := (M.pure n).opposed false
  anti := fun _ _ h => Submodule.map_mono (Submodule.comap_mono (M.down h))
  top := by
    rw [Mixed.grF,a.zero,Submodule.comap_top,Submodule.map_top,LinearMap.range_eq_top]
    exact Submodule.mkQ_surjective _
  bot := DeligneLayers.vanishes M a n _ (by omega)

variable {U':Type} [AddCommGroup U'] [Module ℂ U'] {P:Set U'} {N:Mixed P}
  {f:V→ₗ[ℂ]U'} (s:M.Maps N f) (A:DeligneLayers.Layer P (N.prev n) (N.W n) N.F n)
abbrev gr := DeligneGradedMap.map s (↑n-1) n
theorem real (x:M.gr n) : A.H.conjugate (gr n s x)=gr n s (conjugate (M.gr_full n) x) := by
  rw [A.real]
  exact natural (M.gr_full n) A.full (gr n s) (DeligneGradedMap.rational s _ _) x
theorem pieces (i:Fin (n+1)) :
    DelignePolarizedSum.piece (M.gr_full n) n (M.grF n) i ≤ (A.H.H i).comap (gr n s) := by
  intro x hx
  have t := DelignePolarizedSub.component A.polarization i
  change N.grF n (0+i.val)⊓(N.grF n (n-(0+i.val))).comap (conjugate (N.gr_full n))=A.H.H i at t
  rw [zero_add] at t
  rw [←t]
  constructor
  · exact DeligneGradedMap.hodge s _ _ _ hx.1
  change conjugate (N.gr_full n) (gr n s x)∈N.grF n (n-i.val)
  rw [←A.real,real]
  exact DeligneGradedMap.hodge s _ _ _ hx.2
theorem preserve (b:MapsTo f L P) :
    MapsTo (gr n s) (M.grL n) (N.grL n) := by
  rintro _ ⟨x,h,rfl⟩
  exact ⟨DeligneGradedMap.step s n x,b h,rfl⟩
end SharpPeriods.DeligneProductGrades


end

/-! ## A faithful integral family detects graded polarizability -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductGrades
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))

open DeligneMixedProduct (Exact project mixed maps)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DelignePolarizedSum (Ready Preserves)
variable [Fintype ι] {U} {M:Mixed L} {f:∀i,V→ₗ[ℂ]T i}
    (p:∀i,M.Maps (U i) (f i)) (a:Effective M) (b:∀i,MapsTo (f i) L (K i))
    (n:ℕ) (g:∀x:M.gr n,(∀i,gr n (p i) x=0) → x=0)
    (D:∀i,DeligneLayers.Layer (K i) ((U i).prev n) ((U i).W n) (U i).F n)
omit [Fintype ι] in
include g b in
theorem preserves : Preserves (fun i => (D i).H) (fun i => gr n (p i))
    (v:=M.gr_full n) (F:=M.grF n) where
  faith := g
  real i := real n (p i) (D i)
  graded j i := pieces n (p i) (D i) j
  integers i _ x _ y := (D i).integral _ (preserve n (p i) (b i) x) _ (preserve n (p i) (b i) y)

def layer : DeligneLayers.Layer L (M.prev n) (M.W n) M.F n :=
  let P := DelignePolarizedSum.result (ready a n) (preserves p b n g D)
  ⟨_,P.H,P.real,P.integral,P.steps⟩

theorem layer_pair (x y:M.gr n) : (layer p a b n g D).H.B x y =
    ∑i,(D i).H.B (gr n (p i) x) (gr n (p i) y) :=
  DelignePolarizedSum.pairing (fun i => (D i).H) (fun i => gr n (p i)) _ _

omit [Fintype ι] in
theorem faithful (s:∀x,(∀i,f i x∈(U i).prev n) → x∈M.prev n) (x:M.gr n)
    (h:∀i,gr n (p i) x=0) : x=0 := by
  obtain ⟨v,rfl⟩ := (low (M.prev n) (M.W n)).mkQ_surjective x
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine s v.val fun i => ?_
  exact (Submodule.Quotient.mk_eq_zero (low ((U i).prev n) ((U i).W n))).mp (h i)

end SharpPeriods.DeligneProductGrades


end

/-! ## A finite product carries an integral polarization on each grade -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProductGrades
open Hodge RationalHodge DeligneGeometry
variable {V ι : Type} [AddCommGroup V] [Module ℂ V] {T:ι→Type}
  [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
  (e:V≃ₗ[ℂ](∀i,T i)) {L:Set V} {K:∀i,Set (T i)}
  (v:Full L) (U:∀i,Mixed (K i))

open DeligneMixedProduct (Exact project mixed maps)
open DeligneGradedPolarization (All)
open DeligneEffective (Effective)
open DelignePolarizedSum (Ready Preserves)
variable [Finite ι] (t:Exact e (L:=L) (K:=K))
theorem polarized (a:∀i,Effective (U i)) (h:∀i,All (U i)) : All (mixed e v U t) := by
  intro n
  let _ := Fintype.ofFinite ι
  let p := maps e v U t
  let C := fun i => (DeligneLayers.construct (U i) (a i) n (h i n)).some
  let B := layer p (DeligneMixedProduct.effective e v U t a) (fun i x h => (t x).mp h i) n
    (faithful p n (fun _ h => h)) C
  exact ⟨B.polarization⟩
structure Claims : Prop where
  product : ∀(V ι:Type) [AddCommGroup V] [Module ℂ V] [Finite ι] (T:ι→Type)
    [∀i,AddCommGroup (T i)] [∀i,Module ℂ (T i)]
    (e:V≃ₗ[ℂ](∀i,T i)) (L:Set V) (K:∀i,Set (T i)) (v:Full L) (U:∀i,Mixed (K i))
    (t: Exact e (L:=L) (K:=K)), (∀i, Effective (U i)) → (∀i,All (U i)) → All (mixed e v U t)
theorem verified : Claims := ⟨fun _ _ _ _ _ _ _ _ e _ _ v U t => polarized e v U t⟩
end SharpPeriods.DeligneProductGrades
