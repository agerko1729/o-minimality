module

public import PeriodBoundaryDisjoint.Theorem
public import PeriodBoundarySum.Theorem

@[expose] public section

/-!
# Independence from enlargement of the marking
-/

namespace SharpPeriods.BoundaryCanonical

open Set Function Filter Topology CategoryTheory RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Algebraic probes of an affine pair by moving lines
-/

section d52test

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

structure Probe (R:Type)[CommRing R][Algebra ℂ R] extends BoundarySum.Line ℂ where
  f:R→ₐ[ℂ]P.Ring

abbrev Vec (D:Set (Points R)):=Cohomology (pair D) 1
abbrev Sub (D:Set (Points R)):=Submodule ℂ (Vec D)
abbrev forget (h:V⊆D):=pull 1 (DeligneFiniteMarks.arrow h)

namespace Probe
variable (A:Probe R)
abbrev X:=MarkedLine.Line A.P.a
abbrev marks:=MarkedLine.marks A.P.a A.M.b
abbrev object:=DeligneLineBetti.pair A.M
def image:C(A.X,Points R):=(DeligneModification.map (specMap A.f)).comp (homeomorph A.P)
theorem eval (x:A.X):A.image x=specMap ((atPoint A.P x).comp A.f):=(Schemes.spec_comp _ _).symm
abbrev Hits (D:Set (Points R)):=MapsTo A.image A.marks D
def arrow (h:A.Hits D):A.object⟶pair D:=ofMap A.image h
abbrev sub (b:Bool):Submodule ℂ (Cohomology A.object 1):=
  if b then DeligneLineHodge.F₁ (distinct A.M) else DeligneLineHodge.W₀ (distinct A.M)
theorem compl:IsCompl (A.sub false) (A.sub true):=DeligneLineHodge.splitting (distinct A.M)
end Probe

def tested (D:Set (Points R))(b:Bool):Sub D:=
  ⨅ (A:Probe R) (h:A.Hits D),(A.sub b).comap (pull 1 (A.arrow h))
theorem tests {v:Vec D}{b:Bool}:v∈tested D b ↔ ∀ (A:Probe R)(h:A.Hits D),pull 1 (A.arrow h) v∈A.sub b:=by
  simp only [tested,Submodule.mem_iInf,Submodule.mem_comap]

def contribution (h:V⊆D)(b:Bool):Sub V:=(tested D b).map (forget h)
def intrinsic (V:Set (Points R))(b:Bool):Sub V:=⨅(D:Set (Points R))(_:D.Finite)(h:V⊆D),contribution h b

theorem check {v:Vec V}{b:Bool}:v∈intrinsic V b ↔ ∀(D:Set (Points R))(_:D.Finite)(h:V⊆D),v∈contribution h b:=by
  simp only [intrinsic,Submodule.mem_iInf]

end d52test

/-!
## Naturality of both intrinsic steps on finite markings
-/

section d52nat

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

theorem weaker (h:V⊆D)(g:D⊆L)(b:Bool):contribution (h.trans g) b≤contribution h b:=by
  rintro u ⟨v,hv,rfl⟩
  refine ⟨forget g v,tests.mpr (fun A t=>?_),?_⟩
  · have e:A.Hits L:=fun _ x=>g (t x)
    have p:A.arrow t≫DeligneFiniteMarks.arrow g=A.arrow e:=by ext <;> rfl
    exact Eq.mp (congrArg (fun z=>z∈A.sub b)
      (p ▸ BettiModel.compound (A.arrow t) (DeligneFiniteMarks.arrow g) 1 v)) (tests.mp hv A e)
  have e:DeligneFiniteMarks.arrow h≫DeligneFiniteMarks.arrow g=DeligneFiniteMarks.arrow (h.trans g):=by ext <;>rfl
  exact (BettiModel.compound _ _ _ v).symm.trans (congrArg (fun f=>pull 1 f v) e)

variable (p:R→ₐ[ℂ]S)
def Probe.pre (A:Probe S):Probe R:=⟨A.toLine,A.f.comp p⟩
theorem Probe.compose (A:Probe S)(x:A.X):along (specMap p) (A.image x)=(A.pre p).image x:=by
  change A.image x≫specMap p=_
  rw [A.eval,←Schemes.spec_comp]
  exact ((A.pre p).eval x).symm

theorem pulls (h:Valid p U V)(b:Bool):tested V b≤(tested U b).comap (pull 1 (move p h)):=by
  intro v hv
  apply tests.mpr
  intro A ha
  have k:(A.pre p).Hits V:=fun x hx=>A.compose p x ▸ h (ha hx)
  have eqn:A.arrow ha≫move p h=(A.pre p).arrow k:=by
    apply Cycles.Transport.pair_ext
    ext x
    exact A.compose p x
  have q:=BettiModel.compound (A.arrow ha) (move p h) 1 v
  rw [eqn] at q
  exact q ▸ (tests.mp hv (A.pre p) k)

theorem natural (e:V.Finite)(h:Valid p U V)(b:Bool):
    intrinsic V b≤(intrinsic U b).comap (pull 1 (move p h)):=by
  intro v hv
  refine check.mpr (fun K hk u=>?_ )
  let L:=V∪(along (specMap p) '' K)
  have hl:V⊆L:=subset_union_left
  have ho:Valid p K L:=fun x hx=>.inr ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩:=check.mp hv L (e.union (hk.image _)) hl
  refine ⟨pull 1 (move p ho) z,pulls p ho b hz,?_⟩
  have eqn:DeligneFiniteMarks.arrow u≫move p ho=move p h≫DeligneFiniteMarks.arrow hl:=by ext <;>rfl
  exact (BettiModel.compound _ _ _ z).symm.trans
    ((congrArg (fun f=>pull 1 f z) eqn).trans (BettiModel.compound _ _ _ z))

end d52nat

/-!
## Reduction of all probes to a finite list of normalization maps
-/

section d52factor

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

namespace Probe
variable (A B:Probe R)(g:B.P.Ring→ₐ[ℂ]A.P.Ring)
def bridge:C(A.X,B.X):=ContinuousMap.comp (homeomorph B.P).symm
  ((DeligneModification.map (specMap g)).comp (homeomorph A.P))
theorem evaluates (x:A.X):atPoint B.P (bridge A B g x)=(atPoint A.P x).comp g:=by
  apply Schemes.spec_inj
  rw [Schemes.spec_comp]
  exact (homeomorph B.P).apply_symm_apply _

theorem commute (h:g.comp B.f=A.f)(x:A.X):B.image (bridge A B g x)=A.image x:=by
  rw [eval,eval,evaluates,AlgHom.comp_assoc,h]

def Complete (D:Set (Points R)):=A.marks=A.image ⁻¹' D
theorem hits (h:A.Complete D):A.Hits D:=h.le

theorem inherit (j:g.comp B.f=A.f)(h:A.Hits D)(k:B.Complete D)(b:Bool){v:Vec D}
    (hv:pull 1 (B.arrow (B.hits k)) v∈B.sub b):pull 1 (A.arrow h) v∈A.sub b:=by
  let f:A.object⟶B.object:=ofMap (bridge A B g) (fun x hx=>k.ge (by
    change B.image (bridge A B g x)∈D;rw [commute _ _ _ j];exact h hx))
  have e:f≫B.arrow (B.hits k)=A.arrow h:=by
    apply Cycles.Transport.pair_ext
    ext x
    exact commute _ _ _ j x
  rw [←e,BettiModel.compound]
  cases b
  · exact DeligneLineHodge.pull_weight B.M A.M f hv
  exact DeligneLineHodge.pull_hodge B.M A.M f g (evaluates _ _ _) hv
end Probe

variable {ι:Type}(C:ι→Probe R)
def Factors:=∀A:Probe R,∃(i:ι)(g:(C i).P.Ring→ₐ[ℂ]A.P.Ring),g.comp (C i).f=A.f
def Reaches (C:ι→Probe R)(h:∀i,(C i).Complete D):=
  Surjective (fun v:Vec D=>fun i=>pull 1 ((C i).arrow ((C i).hits (h i))) v)

theorem compute (g:Factors C)(h:∀i,(C i).Complete D)(b:Bool)(v:Vec D):
    v∈tested D b ↔ ∀i,pull 1 ((C i).arrow ((C i).hits (h i))) v∈(C i).sub b:=by
  refine ⟨fun a _=>tests.mp a _ _,fun a=>tests.mpr (fun A t=>?_ )⟩
  obtain ⟨i,p,hp⟩:=g A
  exact A.inherit _ p hp t (h i) b (a i)

end d52factor

/-!
## Exhaustion by the bottom weight and first Hodge subspaces
-/

section d52span

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

variable {ι:Type}(C:ι→Probe R)

theorem spans (g:Factors C)(h:∀i,(C i).Complete D)(e:Reaches C h):tested D false⊔tested D true=⊤:=by
  apply top_unique
  intro v _
  let r:=fun i=>pull 1 ((C i).arrow ((C i).hits (h i)))
  have hh (i):∃a∈(C i).sub false,∃b∈(C i).sub true,a+b=r i v:=
    Submodule.mem_sup.mp ((C i).compl.sup_eq_top.ge Submodule.mem_top)
  choose a ha b hb eqn using hh
  obtain ⟨x,hx⟩:=e a
  have hx' (i):r i x=a i:=congrFun hx i
  refine Submodule.mem_sup.mpr ⟨x,(compute C g h false x).mpr (fun i=>?_),v-x,
    (compute C g h true _).mpr (fun i=>?_ ),add_sub_cancel _ _⟩
  · change r i x∈_
    rw [hx'];exact ha i
  change r i (v-x)∈_
  rw [map_sub,hx',←eqn,add_sub_cancel_left]
  exact hb i

theorem reflects {X:Type}[AddCommGroup X][Module ℂ X]{B C E F:Submodule ℂ X}
    (k:B⊔C=⊤)(e:B≤E)(c:C≤F)(d:Disjoint E F):E=B:=by
  rw [←inf_top_eq E,←k,sup_comm B C,←inf_sup_assoc_of_le _ e,(d.mono_right c).eq_bot,bot_sup_eq]

end d52span

/-!
## Independence from enlargement of the marking
-/

section d52equal

open scoped Classical Schemes AffineRings
open DeligneRationalCurves (Points move Valid)
open DeligneLineBetti (atPoint distinct)
open Schemes (specMap affine along)
open Cycles.Transport (pair ofMap)
open DeligneNormalizedLine (homeomorph)
open DeligneKummer (Poles Marks)
variable {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
  {V D L:Set (Points R)}{U:Set (Points S)}

theorem joint (h:V⊆D)(d:D.Finite)(e:tested D false⊔tested D true=⊤):
    contribution h false⊔contribution h true=⊤:=by
  have:=BaseChange.affine_t2 R
  have:=d.to_subtype
  have:=(d.subset h).to_subtype
  rw [contribution,contribution,←Submodule.map_sup,e,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (DeligneFiniteMarks.surjective h)

theorem determined (h:V⊆D)(d:D.Finite)(g:Disjoint (contribution h false) (contribution h true))
    (s:∀L:Set (Points R),D⊆L→L.Finite→tested L false⊔tested L true=⊤)(b:Bool):
    intrinsic V b=contribution h b:=by
  refine le_antisymm (fun _ hv=>check.mp hv D d h) (fun z hz=>check.mpr (fun K k u=>?_))
  let L:=D∪K
  have e:D⊆L:=subset_union_left
  have f:K⊆L:=subset_union_right
  have a:=joint (h.trans e) (d.union k) (s _ e (d.union k))
  have w:=weaker h e false
  have t:=weaker h e true
  have eqn:contribution h b=contribution (h.trans e) b:=by
    cases b
    · exact reflects a w t g
    exact reflects ((sup_comm ..).trans a) t w g.symm
  exact weaker u f b (eqn ▸ hz)

end d52equal

end
end SharpPeriods.BoundaryCanonical
