module

public import PeriodPurePrincipal.Fractions

@[expose] public section

/-! # Algebraic compatibility after clearing denominators -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePrincipal
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

def Agrees (s:Fraction D.l)(t:Fraction D.r)(η:F B):=
  g t.q • DeRham.pull f 1 s.top - f s.q • DeRham.pull g 1 t.top=(f s.q*g t.q) • η

variable {D} {s s':Fraction D.l}{t t':Fraction D.r}{η η':F B}

theorem Agrees.swap (p:Agrees D s t η):Agrees (flip D) t s (-η):=by
  unfold Agrees
  rw [smul_neg,mul_comm,←p,neg_sub]

theorem Agrees.merge (p:Agrees D s t η)(q:Agrees D s' t' η'):Agrees D (s.plus s') (t.plus t') (η+η'):=by
  unfold Agrees Fraction.plus
  simp only [map_mul,map_add,DeRham.pull_smul,smul_add,smul_smul]
  rw [show f s.q * f s'.q * (g t.q*g t'.q)=(f s'.q*g t'.q)*(f s.q*g t.q) by ring,
    mul_smul _ _ η,←p,show (f s'.q*g t'.q)*(f s.q*g t.q)=(f s.q*g t.q)*(f s'.q*g t'.q) by ring,
    mul_smul _ _ η',←q]
  module

theorem Agrees.multiple (p:Agrees D s t η)(c:ℂ):Agrees D (s.scale c) (t.scale c) (c • η):=by
  change g t.q • DeRham.pull f 1 (c • s.top)-f s.q • DeRham.pull g 1 (c • t.top)=(f s.q*g t.q) • (c • η)
  rw [←IsScalarTower.algebraMap_smul R c,←IsScalarTower.algebraMap_smul S c,←IsScalarTower.algebraMap_smul B c,
    DeRham.pull_smul,DeRham.pull_smul,f.commutes,g.commutes,smul_comm (g t.q),smul_comm (f s.q),
    ←smul_sub,p,smul_comm]

theorem Agrees.regular (l:F R)(r:F S):Agrees D (Fraction.regular D.l l) (Fraction.regular D.r r) (DeRham.pull f 1 l-DeRham.pull g 1 r):=by
  simp only [Agrees,Fraction.regular,map_one,one_smul,one_mul]

theorem Agrees.read (p:Agrees D s t η)(k:x∈O D.o)(l:get D.l s.q x≠0)(r:get D.r t.q x≠0):
    s.values A h x-t.values A h x=form A h D.o η x:=by
  have v:=congrArg (fun z:F B=>form A h D.o z x) p
  rw [map_sub,Pi.sub_apply,scalar _ _ _ _ _ k,scalar _ _ _ _ _ k,scalar _ _ _ _ _ k,
    natural _ _ _ _ _ D.wl _ k,natural _ _ _ _ _ D.wr _ k] at v
  simp only [get_mul,Pi.mul_apply,restrict _ _ _ D.wl _ k,restrict _ _ _ D.wr _ k] at v
  unfold Fraction.values
  field_simp
  linear_combination v

theorem Agrees.near [T1Space (Point X)](p:Agrees D s t η)(k:x∈O D.o):
    ∀ᶠy in 𝓝 x,y≠x→s.values A h y-t.values A h y=form A h D.o η y:=by
  filter_upwards [(opened D.o).mem_nhds k,s.nonzero (subs D k).1,t.nonzero (subs D k).2] with y w l r b
  exact p.read A h w (l b) (r b)

end SharpPeriods.PurePrincipal
