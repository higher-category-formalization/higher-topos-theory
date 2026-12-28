module

public import HigherToposTheory.Chapter7.GeometricPointEtaleInfinity
public import HigherToposTheory.Chapter7.GeometricPointTwoCopyCech
public import HigherToposTheory.Chapter7.BoundedHypercoverShapeEquivalence
import all HigherToposTheory.Chapter7.BoundedHypercoverProSpace
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.BoundedSplitHypercover
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
import HigherToposTheory.Chapter7.HypercoverSplitGlobalSectionsRecognition
import HigherToposTheory.Chapter7.ToposShape.ShapeEquivalence
import HigherToposTheory.Chapter6.FinalInfinityTopos
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

/-! Hypercomplete étale shape at the geometric point on the canonical ordinary-site model. -/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite SSet AlgebraicGeometry
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial Cardinal

namespace HigherToposTheory.HypercoverInitiality.GeometricPointEtale

open HypercoverIndex CoherentHypercoverIndex DerivedHypercoverColimit
open HoyoisFullDHI HoyoisTestSpaceNaturality StrictHypercoverMapping ToposShape
open HypercoverFiniteRefinement

universe u
variable (K : Type u) [Field K] [IsSepClosed K]

def basisTerminal : IsTerminal (star : Chart.{u}) :=
  IsTerminal.ofUniqueHom (fun T ↦ Discrete.eqToHom (Subsingleton.elim T.as star.as))
    (fun _ _ ↦ Subsingleton.elim _ _)

def namedBasisSections : GeometricMorphism.{u, u + 1}
    (hypercompletion (BasisSheaves K)).toSSet spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (topology K)
  namedGlobalSections (topology K) basisTerminal A.a A.L A.ha A.hL A.haLex A.hLLex

def namedEtaleSections : GeometricMorphism.{u, u + 1}
    (hypercompletion (EtaleSheaves K)).toSSet spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (smallAffineEtaleTopology K)
  namedGlobalSections (smallAffineEtaleTopology K) (smallAffinePointTerminal K)
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- The comparison of the actual hypercomplete models intertwines the specified global
sections and constant-space functors up to coherent homotopy. -/
theorem exists_namedSectionsTransport :
    ∃ p : GeometricMorphism.{u, u + 1} (hypercompletion (EtaleSheaves K)).toSSet
        (hypercompletion (BasisSheaves K)).toSSet,
      SSet.categoricalEquivalences p.pushforward ∧
      SSet.categoricalEquivalences p.inverseImage ∧
      AreHomotopic (p.pushforward ≫ (namedBasisSections K).pushforward)
        (namedEtaleSections K).pushforward ∧
      AreHomotopic ((namedBasisSections K).inverseImage ≫ p.inverseImage)
        (namedEtaleSections K).inverseImage := by
  obtain ⟨e, he⟩ := exists_etaleHypercompletionEquiv K
  let hX := (namedEtaleSections K).sourceTopos
  let hY := (namedBasisSections K).sourceTopos
  obtain ⟨p, hp, h₁, h₂⟩ := exists_geometricMorphism_of_equivalence hX hY he
  let := hX.quasicategory
  let := hY.quasicategory
  have hinv : SSet.categoricalEquivalences p.inverseImage :=
    (categoricalEquivalences_iff_exists_inverse p.inverseImage).2
      ⟨_, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₂,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h₁⟩
  exact ⟨p, hp.symm ▸ he, hinv,
    areHomotopic_pushforward_to_spaces (p.comp (namedBasisSections K)) (namedEtaleSections K),
    areHomotopic_inverseImage_to_spaces (p.comp (namedBasisSections K)) (namedEtaleSections K)⟩

/-- The named canonical directed comparison on the geometric point basis. -/
def basisShapeComparison :
    Edge (toposShape (namedBasisSections K)) (boundedProVertex (topology K) star) :=
  let A := fixedGlobalSectionsSiteData (topology K)
  boundedActualProComparison (topology K) basisTerminal A.a A.L A.ha A.hL A.haLex A.hLLex

omit [IsSepClosed K] in
theorem basisShapeComparison_isIso : IsIso (homMk (basisShapeComparison K)) :=
  boundedActualProComparison_isIso_of_site (topology K) basisTerminal

set_option backward.isDefEq.respectTransparency false in
/-- The actual geometric-point étale hypercomplete shape maps to the canonical
bounded hypercover pro-space through the named ordinary-site comparison. -/
theorem exists_etaleShapeComparison :
    ∃ p : GeometricMorphism.{u, u + 1} (hypercompletion (EtaleSheaves K)).toSSet
        (hypercompletion (BasisSheaves K)).toSSet,
      IsIso (shapeMap p (namedBasisSections K) (namedEtaleSections K) ≫
        homMk (basisShapeComparison K)) := by
  obtain ⟨p, _, hp, _⟩ := exists_namedSectionsTransport K
  have : IsIso (shapeMap p (namedBasisSections K) (namedEtaleSections K)) :=
    (isShapeEquivalence_iff p (namedBasisSections K) (namedBasisSections K)
      (namedEtaleSections K)).1 (isShapeEquivalence_of_categoricalEquivalences p _ hp)
  have := basisShapeComparison_isIso K
  exact ⟨p, inferInstance⟩

local notation "H" => ObjectClass.split (topology K) star

omit [IsSepClosed K] in
private theorem exists_boundedPointCech (A : Type u) [Finite A] [Nonempty A] :
    ∃ i : BoundedSplitHypercover.Index (topology K) star,
      Nonempty (decode H i ≅ pointCechHypercover K A) := by
  let a := pointCechHypercover K A
  obtain ⟨code, ⟨e⟩⟩ :=
    BoundedSplitHypercover.decode_essImage (A := BoundedSplitHypercover.Carrier Chart.{u})
      a.obj.left (fun T n ↦ by
        let : Finite (a.obj.left.obj (op T) _⦋n⦌) := pointCech_finite A T n
        rw [BoundedSplitHypercover.Carrier, Cardinal.mk_out, BoundedSplitHypercover.siteCardinal]
        exact Cardinal.mk_le_aleph0.trans (le_max_left _ _))
  let i : BoundedSplitHypercover.Index (topology K) star :=
    ⟨⟨code, e.hom ≫ a.obj.hom⟩, BoundedSplitHypercover.split_of_iso _ e a.property⟩
  exact ⟨i, ⟨ObjectProperty.isoMk _ (Over.isoMk e rfl)⟩⟩

def schemeKanDiagram : PointHypercover K ⥤ KanCat.{u} where
  obj a := ⟨exInfinity.obj ((schemeComponentDiagram K).obj a), kanComplex_exInfinity _⟩
  map r := ObjectProperty.homMk (exInfinity.map ((schemeComponentDiagram K).map r))
  map_id a := by
    apply ObjectProperty.hom_ext
    change exInfinity.map ((schemeComponentDiagram K).map (𝟙 a)) = 𝟙 _
    rw [(schemeComponentDiagram K).map_id, exInfinity.map_id]
  map_comp r s := by
    apply ObjectProperty.hom_ext
    change exInfinity.map ((schemeComponentDiagram K).map (r ≫ s)) =
      exInfinity.map ((schemeComponentDiagram K).map r) ≫ exInfinity.map ((schemeComponentDiagram K).map s)
    rw [(schemeComponentDiagram K).map_comp, exInfinity.map_comp]

def geometricColimitIso (a : PointHypercover K) :
    colimit a.obj.left ≅ (schemeComponentDiagram K).obj a :=
  degreewiseComponentsIso a.obj.left ≪≫ (originalSchemeComponentIso K).app a

set_option backward.isDefEq.respectTransparency false in
private theorem geometricColimitIso_naturality {a b : PointHypercover K} (r : a ⟶ b) :
    colimMap r.hom.left ≫ (geometricColimitIso K b).hom =
      (geometricColimitIso K a).hom ≫ (schemeComponentDiagram K).map r := by
  dsimp only [geometricColimitIso, Iso.trans_hom]
  rw [← Category.assoc, degreewiseComponentsIso_naturality, Category.assoc]
  exact congrArg ((degreewiseComponentsIso a.obj.left).hom ≫ ·)
    ((originalSchemeComponentIso K).hom.naturality r)

def geometricKanIso {a b : PointHypercover K} (e : a ≅ b) :
    toKan.obj (complete a) ≅ (schemeKanDiagram K).obj b :=
  ObjectProperty.isoMk _ (show (toKan.obj (complete a)).obj ≅ ((schemeKanDiagram K).obj a).obj from
    exInfinity.mapIso (geometricColimitIso K a)) ≪≫ (schemeKanDiagram K).mapIso e

set_option backward.isDefEq.respectTransparency false in
theorem boundedToSpaces_schemeRefinement
    {i j : BoundedSplitHypercover.Index (topology K) star} {a b : PointHypercover K}
    (e : decode H i ≅ a) (f : decode H j ≅ b) (r : a ⟶ b) :
    (boundedToSpaces (topology K) star).app (op ⦋1⦌) (boundedRefinement (topology K) star
      (e.hom ≫ r ≫ f.inv)) =
      (spacesEdgeOfHom ((geometricKanIso K e).hom ≫ (schemeKanDiagram K).map r ≫
        (geometricKanIso K f).inv)).edge := by
  rw [boundedToSpaces_refinement]
  apply congrArg (fun g ↦ (spacesEdgeOfHom g).edge)
  apply (cancel_mono (geometricKanIso K f).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ObjectProperty.hom_ext
  let t := e.hom ≫ r ≫ f.inv
  change exInfinity.map (colimMap t.hom.left) ≫
      (exInfinity.map (geometricColimitIso K (decode H j)).hom ≫
        exInfinity.map ((schemeComponentDiagram K).map f.hom)) =
    (exInfinity.map (geometricColimitIso K (decode H i)).hom ≫
        exInfinity.map ((schemeComponentDiagram K).map e.hom)) ≫
      exInfinity.map ((schemeComponentDiagram K).map r)
  rw [← Category.assoc, ← Functor.map_comp, geometricColimitIso_naturality, Functor.map_comp]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show t ≫ f.hom = e.hom ≫ r by simp [t]]

def completedCopyLabel (A : Type u) [Nonempty A] (a : A) :
    ((schemeKanDiagram K).obj (pointCechHypercover K A)).obj _⦋0⦌ :=
  (exInfinityUnit.app _).app (op ⦋0⦌) (cechComponentLabel K A a)

theorem completedCoverLabels_moving :
    let l := completedCopyLabel K twoCopies (ULift.up false)
    let r := completedCopyLabel K twoCopies (ULift.up true)
    l ≠ r ∧
      ((schemeKanDiagram K).map (pointCechRefinement K foldCopies)).hom.app (op ⦋0⦌) l =
        ((schemeKanDiagram K).map (pointCechRefinement K foldCopies)).hom.app (op ⦋0⦌) r := by
  dsimp only
  have hm := (NatTrans.mono_iff_mono_app _).1
    (mono_exInfinityUnit_app ((schemeComponentDiagram K).obj (pointCechHypercover K twoCopies)))
    (op ⦋0⦌)
  refine ⟨((CategoryTheory.mono_iff_injective _).1 hm).ne (pointCechRefinement_moving K).1, ?_⟩
  let g := (schemeComponentDiagram K).map (pointCechRefinement K foldCopies)
  have h (x : ((schemeComponentDiagram K).obj (pointCechHypercover K twoCopies)).obj (op ⦋0⦌)) :
      (exInfinity.map g).app (op ⦋0⦌) ((exInfinityUnit.app _).app (op ⦋0⦌) x) =
       (exInfinityUnit.app _).app (op ⦋0⦌) (g.app (op ⦋0⦌) x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (exInfinityUnit.naturality g) (op ⦋0⦌)) x).symm
  exact (h _).trans ((congrArg _ (pointCechRefinement_moving K).2).trans (h _).symm)

theorem exists_boundedTwoCopyRefinement :
    ∃ (i j : BoundedSplitHypercover.Index (topology K) star)
      (e : decode H i ≅ pointCechHypercover K twoCopies)
      (f : decode H j ≅ pointCechHypercover K oneCopy),
      (boundedToSpaces (topology K) star).app (op ⦋1⦌) (boundedRefinement (topology K) star
        (e.hom ≫ pointCechRefinement K foldCopies ≫ f.inv)) =
        (spacesEdgeOfHom ((geometricKanIso K e).hom ≫
          (schemeKanDiagram K).map (pointCechRefinement K foldCopies) ≫
          (geometricKanIso K f).inv)).edge := by
  obtain ⟨i, ⟨e⟩⟩ := exists_boundedPointCech K twoCopies
  obtain ⟨j, ⟨f⟩⟩ := exists_boundedPointCech K oneCopy
  exact ⟨i, j, e, f, boundedToSpaces_schemeRefinement K e f _⟩

end HigherToposTheory.HypercoverInitiality.GeometricPointEtale
