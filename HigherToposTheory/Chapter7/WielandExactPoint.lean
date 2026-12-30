module

public import HigherToposTheory.Chapter7.PadicAbelianStalk
public import Mathlib.CategoryTheory.Sites.Point.OfIsCofiltered
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The projection tower as an exact point of the Wieland site

Mathlib's point constructed from the actual cofiltered tower of p-adic
quotients has its abelian sheaf fiber naturally isomorphic to the
existing abelian stalk. The native point fiber is exact, so taking the
underlying abelian group of the actual discrete stalk coefficient
preserves short exact sequences. This is a prerequisite for comparing
ordinary sheaf and continuous cohomology in HTT Warning 7.2.2.31
(April 2017, printed p.736 / PDF p.754).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime]

local instance : InitiallySmall.{0} ℕᵒᵖ := initiallySmall_of_essentiallySmall _

/-- The actual cofiltered tower of original finite p-adic quotients with its
canonical projections. -/
def wielandProjectionTower (p : ℕ) [Fact p.Prime] : ℕᵒᵖ ⥤ WielandObj p where
  obj n := ⟨n.unop⟩
  map f := proj (leOfHom f.unop)
  map_id n := proj_rfl n.unop
  map_comp f g := (proj_comp (leOfHom f.unop) (leOfHom g.unop)).symm

/-- A covering sieve pulled back to any tower stage contains a projection
from another stage. This is Mathlib's cofiltered-point cover condition. -/
theorem wielandProjectionTower_cover (p : ℕ) [Fact p.Prime] ⦃X : WielandObj p⦄
    (S : Sieve X) (hS : S ∈ wielandTopology p X) ⦃U : ℕᵒᵖ⦄
    (f : (wielandProjectionTower p).obj U ⟶ X) :
    ∃ (Y : WielandObj p) (g : Y ⟶ X) (_ : S g) (V : ℕᵒᵖ)
      (q : V ⟶ U) (a : (wielandProjectionTower p).obj V ⟶ Y),
      a ≫ g = (wielandProjectionTower p).map q ≫ f := by
  have h := (wielandTopology p).pullback_stable f hS
  change S.pullback f ∈ wielandTopology p ⟨U.unop⟩ at h
  obtain ⟨m, hm, hs⟩ := exists_proj_mem_of_mem_wielandTopology p h
  refine ⟨⟨m⟩, proj hm ≫ f, hs, op m, (homOfLE hm).op, 𝟙 _, ?_⟩
  simp [wielandProjectionTower]

/-- The native point of the ordinary Wieland site represented by the actual
projection tower. -/
def wielandProjectionPoint (p : ℕ) [Fact p.Prime] : (wielandTopology p).Point.{0} :=
  GrothendieckTopology.Point.ofIsCofiltered.{0} (wielandProjectionTower p)
    (wielandProjectionTower_cover p)

/-- The underlying abelian coefficient group functor on the existing native
discrete integral representation category. -/
def discreteIntegralUnderlyingAbelian (p : ℕ) [Fact p.Prime] :
    DiscreteIntegralRep p ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of A.obj
  map f := AddCommGrpCat.ofHom
    { toFun := f.hom.hom
      map_zero' := map_zero _
      map_add' := map_add _ }
  map_id A := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl
  map_comp f g := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

/-- The actual underlying abelian group of the reconstructed stalk coefficient. -/
abbrev abelianStalkUnderlyingAbelian (p : ℕ) [Fact p.Prime] :
    Sheaf (wielandTopology p) AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  abelianSheafToDiscreteIntegralRep p ⋙ discreteIntegralUnderlyingAbelian p

set_option backward.isDefEq.respectTransparency false in
/-- The map on abelian stalk coefficients sends a genuine original colimit
inclusion to the target inclusion composed with the original section map. -/
@[reassoc (attr := simp)]
theorem abelianStalkUnderlyingAbelian_map_ι {F G : Sheaf (wielandTopology p) AddCommGrpCat.{0}}
    (f : F ⟶ G) (n : ℕ) :
    colimit.ι (abelianStalkDiagram F) n ≫ (abelianStalkUnderlyingAbelian p).map f =
      f.hom.app (op ⟨n⟩) ≫ colimit.ι (abelianStalkDiagram G) n := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  have h := (discreteIntegralRepEquivAbelianSheaf p).counitIso.inv.naturality f
  change f ≫ abelianStalkUnit G = abelianStalkUnit F ≫
    (discreteIntegralToAbelianSheaf p).map ((abelianSheafToDiscreteIntegralRep p).map f) at h
  have he := congrArg (fun s : F ⟶ (discreteIntegralToAbelianSheaf p).obj
    (abelianStalkDiscreteIntegralRep G) => (s.hom.app (op ⟨n⟩) x).val) h
  exact he.symm

/-- The native point fiber colimit cocone, reindexed from the double opposite
of the projection tower to the existing abelian stalk diagram. -/
def abelianStalkPointCocone (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    Cocone (abelianStalkDiagram F) :=
  (presheafFiberOfIsCofilteredCocone.{0} (wielandProjectionTower p)
    (wielandProjectionTower_cover p) F.obj).whisker (opOp ℕ)

/-- The native point fiber is the colimit on the actual abelian stalk diagram. -/
def isColimit_abelianStalkPointCocone (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    IsColimit (abelianStalkPointCocone F) :=
  (Functor.Final.isColimitWhiskerEquiv (opOp ℕ) _).symm
    (isColimitPresheafFiberOfIsCofilteredCocone.{0} (wielandProjectionTower p)
      (wielandProjectionTower_cover p) F.obj)

/-- Both native colimits compute the same abelian group. -/
def abelianStalkPointIso (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) :
    abelianStalk F ≅ (wielandProjectionPoint p).sheafFiber.obj F :=
  (colimit.isColimit (abelianStalkDiagram F)).coconePointUniqueUpToIso
    (isColimit_abelianStalkPointCocone F)

/-- The point comparison respects the original finite-stage inclusions. -/
@[reassoc (attr := simp)]
theorem abelianStalkPointIso_hom_ι (F : Sheaf (wielandTopology p) AddCommGrpCat.{0}) (n : ℕ) :
    colimit.ι (abelianStalkDiagram F) n ≫ (abelianStalkPointIso F).hom =
      toPresheafFiberOfIsCofiltered.{0} (wielandProjectionTower p)
        (wielandProjectionTower_cover p) (op n) F.obj :=
  (colimit.isColimit (abelianStalkDiagram F)).comp_coconePointUniqueUpToIso_hom
    (isColimit_abelianStalkPointCocone F) n

set_option backward.isDefEq.respectTransparency false in
/-- The actual underlying abelian group of the reconstructed stalk is
naturally isomorphic to the native exact point fiber. -/
def abelianStalkUnderlyingPointIso (p : ℕ) [Fact p.Prime] :
    abelianStalkUnderlyingAbelian p ≅ (wielandProjectionPoint p).sheafFiber :=
  NatIso.ofComponents abelianStalkPointIso (by
    intro F G f
    apply colimit.hom_ext
    intro n
    rw [← Category.assoc, abelianStalkUnderlyingAbelian_map_ι, Category.assoc,
      abelianStalkPointIso_hom_ι, abelianStalkPointIso_hom_ι_assoc]
    exact (toPresheafFiberOfIsCofiltered_naturality.{0} (wielandProjectionTower p)
      (wielandProjectionTower_cover p) f.hom (op n)).symm)

/-- The abelian stalk functor preserves finite limits, as the original point
fiber does. -/
instance abelianStalkUnderlyingAbelian_preservesFiniteLimits (p : ℕ) [Fact p.Prime] :
    PreservesFiniteLimits (abelianStalkUnderlyingAbelian p) :=
  preservesFiniteLimits_of_natIso (abelianStalkUnderlyingPointIso p).symm

/-- The abelian stalk functor preserves finite colimits, as the original point
fiber does. -/
instance abelianStalkUnderlyingAbelian_preservesFiniteColimits (p : ℕ) [Fact p.Prime] :
    PreservesFiniteColimits (abelianStalkUnderlyingAbelian p) :=
  preservesFiniteColimits_of_natIso (abelianStalkUnderlyingPointIso p).symm

/-- The original native short exact sequences of abelian sheaves remain short
exact on the underlying groups of their actual stalk representations. -/
theorem abelianStalkUnderlyingAbelian_map_shortExact
    (S : ShortComplex (Sheaf (wielandTopology p) AddCommGrpCat.{0})) (hS : S.ShortExact) :
    (S.map (abelianStalkUnderlyingAbelian p)).ShortExact :=
  hS.map_of_exact (abelianStalkUnderlyingAbelian p)

end HigherToposTheory.WielandProfiniteSite
