module

public import PeriodPureConstantGrades.Travel

@[expose] public section

/-! # Parallel polarizations for ordinary variations with constant graded pieces -/

noncomputable section
open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical Topology ComplexOrder
namespace SharpPeriods.PureConstantGrades
open Schemes (Space Point)
open GeometricPeriods (Pair)
open DeligneStrata (Structure)
open DeligneSystems (space hi lo At Layers Span Realized travel slot)
open SaitoPolarizations (Ordinary)
open ConstantGrades (π F onto Loops Paths)
open scoped Schemes
variable {S:Space}[Smooth S.hom]{P:Pair S}{M:Structure P}(v:Ordinary M)
  {d l:ℕ} (j:Fin l) {x y z:Point S}

open FiniteHodge (center reaches centers)
variable (u:Loops M d j)(t:Paths M d j)(B:∀x,At M d l x j)

def push (γ:Path x y):At M d l y j:=by
  let A:=PureTransfer.push (B x).full (B y).full (act v j γ)
    (fun z=>(SaitoPolarizations.integral v γ z).symm) (B x).polarization
  exact ⟨(B y).full,A.H,A.real,A.integral,fun p=>(step v j t γ p).symm.trans (A.steps p)⟩

def layer (x:Point S):At M d l x j:=push v j t B (reaches x).symm.somePath

include u in
theorem initial (g:x=center y)(γ:Path x y)(a b:space M d x j):
    (layer v j t B y).H.B (act v j γ a) (act v j γ b)=(B x).H.B a b:=by
  subst x
  rw [same v j u γ (reaches y).symm.somePath]
  exact PureTransfer.form_eval _ (act v j _) (B _).polarization a b

include u in
theorem preserves (γ:Path x y)(a b:space M d x j):
    (layer v j t B y).H.B (act v j γ a) (act v j γ b)=(layer v j t B x).H.B a b:=by
  let c:=(reaches x).symm.somePath
  obtain ⟨a,rfl⟩:=(act v j c).surjective a
  obtain ⟨b,rfl⟩:=(act v j c).surjective b
  have q:=initial v j u t B (centers γ) (c.trans γ) a b
  rw [join,LinearEquiv.trans_apply,LinearEquiv.trans_apply] at q
  exact q.trans (initial v j u t B rfl c a b).symm

include v in
theorem realize (s:Span M d l)(p:∀x,DeligneGradedPolarization.All (M x))
    (a:∀j:Fin l,Loops M d j)(b:∀j:Fin l,Paths M d j):Realized M d l:=by
  have f (x) (i:Fin l):Nonempty (At M d l x i):=by
    unfold At
    rw [DeligneSystems.upper,DeligneSystems.lower]
    exact DeligneLayers.construct _ (v.effective x) _ (p x _)
  let A:Layers M d l:=fun x i=>layer v i (b i) (fun y=>(f y i).some) x
  have k:SaitoPolarizations.Invariant v A:=fun i _ _ γ=>preserves v i (a i) (b i) _ γ
  exact SaitoPolarizations.realizes v s A (SaitoPolarizations.flat v A k)

def Claims:=∀{S:Space}[Smooth S.hom]{P:Pair S}{M:Structure P},Ordinary M→
  ∀{d l:ℕ},Span M d l→(∀x,DeligneGradedPolarization.All (M x))→
  (∀j:Fin l,Loops M d j)→(∀j:Fin l,Paths M d j)→Realized M d l

theorem verified :Claims:=@realize
end SharpPeriods.PureConstantGrades
