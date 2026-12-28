module

public import HigherToposTheory.Chapter7.SmallEtaleAffineNativeComparison
import HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter6.SubterminalPresheaves

/-! Section values of the original derived comparison at the actual affine charts. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalModelStructure HigherToposTheory.StrictHypercoverMapping
open HigherToposTheory.HoyoisFullDHI
open scoped Simplicial
attribute [local instance] diagramSimplicialEnrichment HigherToposTheory.kanQuillenModelCategory

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

abbrev modelToPresheaves {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :=
  (fixedGlobalSectionsSiteData J).F ≫ hypersheavesToPresheaves J

set_option backward.isDefEq.respectTransparency false in
theorem modelHypersheaf_chartValue {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (x : (bifibrantNerve (fixedGlobalSectionsSiteData J).M) _⦋0⦌)
    (c : C) :
    (presheaves.kanValue ((modelToPresheaves J).app (op ⦋0⦌) x) (nerveObj c)).obj =
      (vertexPresheaf _ x).obj (op c) := by
  let A := fixedGlobalSectionsSiteData J
  change (presheaves.kanValue ((A.F ≫ hypersheavesToPresheaves J).app (op ⦋0⦌) x)
    (nerveObj c)).obj = _
  rw [A.hF]
  exact kanValue_injectivePresheafComparison_obj A.I A.hIcof A.hIw _ c

set_option backward.isDefEq.respectTransparency false in
/-- A chart arrow acts on the chosen native hypersheaf by the original simplicial
presheaf's contravariant map. -/
theorem modelHypersheaf_chartMap {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (x : (bifibrantNerve (fixedGlobalSectionsSiteData J).M) _⦋0⦌)
    {d c : C} (g : d ⟶ c) :
    (presheaves.kanRestriction ((modelToPresheaves J).app (op ⦋0⦌) x) (nerveArrowEdge g)).hom =
      eqToHom (modelHypersheaf_chartValue J x c) ≫ (vertexPresheaf _ x).map g.op ≫
      eqToHom (modelHypersheaf_chartValue J x d).symm := by
  let A := fixedGlobalSectionsSiteData J
  have h : ∀ (hc : (presheaves.kanValue ((A.F ≫ hypersheavesToPresheaves J).app (op ⦋0⦌) x)
          (nerveObj c)).obj = (vertexPresheaf _ x).obj (op c))
        (hd : (vertexPresheaf _ x).obj (op d) =
          (presheaves.kanValue ((A.F ≫ hypersheavesToPresheaves J).app (op ⦋0⦌) x) (nerveObj d)).obj),
        (presheaves.kanRestriction ((A.F ≫ hypersheavesToPresheaves J).app (op ⦋0⦌) x)
          (nerveArrowEdge g)).hom = eqToHom hc ≫ (vertexPresheaf _ x).map g.op ≫ eqToHom hd := by
    rw [A.hF]
    intro hc hd
    exact kanRestriction_injectivePresheafComparison_hom A.I A.hIcof A.hIw _ g
  exact h _ _

set_option backward.isDefEq.respectTransparency false in
theorem kanValue_restrictAffineSpaces (X : Scheme.{u})
    (F : (presheaves (nerve (Site X))) _⦋0⦌) (c : AffineSite X) :
    presheaves.kanValue ((restrictAffineSpaces X).app (op ⦋0⦌) F) (nerveObj c) =
      presheaves.kanValue F (nerveObj ((smallAffineInclusion X).obj c)) := by
  change spaces.vertexEquiv ((presheaves.vertexEquiv _ ((restrictAffineSpaces X).app (op ⦋0⦌) F)).app
    (op ⦋0⦌) ⟨SSet.opObjEquiv.symm (nerveObj c)⟩) =
    spaces.vertexEquiv ((presheaves.vertexEquiv _ F).app
      (op ⦋0⦌) ⟨SSet.opObjEquiv.symm (nerveObj ((smallAffineInclusion X).obj c))⟩)
  rw [restrictAffineSpaces_vertexEquiv]
  have h : (nerveMap (smallAffineInclusion X)).app (op ⦋0⦌) (nerveObj c) =
      nerveObj ((smallAffineInclusion X).obj c) :=
    ComposableArrows.ext (fun i ↦ by fin_cases i; rfl) (fun _ hi ↦ by simp at hi)
  have hv : (presheaves.oppositeLift (nerveMap (smallAffineInclusion X))).app (op ⦋0⦌)
      ⟨SSet.opObjEquiv.symm (nerveObj c)⟩ = ⟨SSet.opObjEquiv.symm (nerveObj ((smallAffineInclusion X).obj c))⟩ :=
    congrArg (fun x ↦ ULift.up (SSet.opObjEquiv.symm x)) h
  exact congrArg (fun x ↦ spaces.vertexEquiv ((presheaves.vertexEquiv _ F).app (op ⦋0⦌) x)) hv

variable (X : Scheme.{u})

abbrev ranVertex (x : (bifibrantNerve (affineModels X).M) _⦋0⦌) :=
  (affineRanLocalNerve X).app (op ⦋0⦌) x

set_option backward.isDefEq.respectTransparency false in
/-- Over an affine chart the original right Kan counit identifies the chosen hull and
affine hypersheaf values. -/
def affineRanChartIso (x : (bifibrantNerve (affineModels X).M) _⦋0⦌) (c : AffineSite X) :
    (presheaves.kanValue ((modelToPresheaves (topology X)).app (op ⦋0⦌)
      (ranVertex X x)) (nerveObj ((smallAffineInclusion X).obj c))).obj ≅
    (presheaves.kanValue ((modelToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) x)
      (nerveObj c)).obj :=
  eqToIso (modelHypersheaf_chartValue (topology X) (ranVertex X x) ((smallAffineInclusion X).obj c)) ≪≫
    ((CategoryTheory.evaluation _ _).obj (op c)).mapIso (affineRanCounitIso X (vertexPresheaf _ x)) ≪≫
    (eqToIso (modelHypersheaf_chartValue (smallAffineTopology X) x c)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The chart comparison commutes with the actual contravariant restriction along
an affine chart map and its image in the hull. -/
theorem affineRanChartIso_naturality (x : (bifibrantNerve (affineModels X).M) _⦋0⦌)
    {d c : AffineSite X} (g : d ⟶ c) :
    (presheaves.kanRestriction ((modelToPresheaves (topology X)).app (op ⦋0⦌)
      (ranVertex X x)) (nerveArrowEdge ((smallAffineInclusion X).map g))).hom ≫
      (affineRanChartIso X x d).hom =
    (affineRanChartIso X x c).hom ≫
      (presheaves.kanRestriction ((modelToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) x)
        (nerveArrowEdge g)).hom := by
  rw [modelHypersheaf_chartMap, modelHypersheaf_chartMap]
  simp only [affineRanChartIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToIso.inv,
    Functor.mapIso_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h := (affineRanCounitIso X (vertexPresheaf _ x)).hom.naturality g.op
  exact congrArg (fun f ↦ eqToHom (modelHypersheaf_chartValue (topology X) (ranVertex X x)
    ((smallAffineInclusion X).obj c)) ≫ f ≫
    eqToHom (modelHypersheaf_chartValue (smallAffineTopology X) x d).symm) h

set_option backward.isDefEq.respectTransparency false in
/-- The original right Kan counit identifies the chart value of literal native
restriction with the original affine hypersheaf value. -/
def affineRanNativeChartIso (x : (bifibrantNerve (affineModels X).M) _⦋0⦌) (c : AffineSite X) :
    (presheaves.kanValue ((affineRanLocalNerve X ≫ modelToPresheaves (topology X) ≫
      restrictAffineSpaces X).app (op ⦋0⦌) x) (nerveObj c)).obj ≅
    (presheaves.kanValue ((modelToPresheaves (smallAffineTopology X)).app (op ⦋0⦌) x)
      (nerveObj c)).obj :=
  eqToIso (congrArg (fun K : KanCat.{u} ↦ K.obj) (kanValue_restrictAffineSpaces X
    ((modelToPresheaves (topology X)).app (op ⦋0⦌) (ranVertex X x)) c)) ≪≫ affineRanChartIso X x c

end HigherToposTheory.SmallEtaleLimitSite
