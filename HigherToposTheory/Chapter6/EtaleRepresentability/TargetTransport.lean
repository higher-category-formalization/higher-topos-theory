module

import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaCoordinates
import all HigherToposTheory.Chapter6.YonedaPointClasses
import all HigherToposTheory.Chapter6.EtaleRepresentability.GeometricEdges
import all HigherToposTheory.Chapter6.LTopRTopDuality
import all HigherToposTheory.Chapter6.EtaleRepresentability.ChartEvaluation
import all HigherToposTheory.Chapter6.EtaleRepresentability.YonedaFamily
import all HigherToposTheory.Chapter6.EtaleSliceFunctor
import all HigherToposTheory.Chapter6.EtaleRepresentabilityTransport
import all HigherToposTheory.Chapter6.EtaleRepresentability.TerminalChart
import HigherToposTheory.Chapter5.RepresentableEvaluationFunctors
import all HigherToposTheory.Chapter6.SmallSheavesOnTopos
import all HigherToposTheory.Chapter6.LTopRepresentableSheaves
import all HigherToposTheory.Chapter6.EtaleRepresentabilityAssembly

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

/-! HTT 6.3.5.25, p. 630. The two variables are the representing topos
and the evaluation topos. The restriction uses Notation 6.3.5.19.
We compare components on representables, keeping the original choices of
the terminal and slice representing bijections from Normalize. -/

private abbrev smallY := locallySmallYonedaEmbedding L.{u} isLocallySmallQuasicategory_LTop
private abbrev row (x : L.{u}.op _⦋0⦌) :=
  (functionSpaceVertexEquiv _ _).symm (LTopRepresentableSheaves.family.app (op ⦋0⦌) x)
private abbrev col (y : L.{u} _⦋0⦌) :=
  (functionSpaceVertexEquiv _ _).symm (smallY.app (op ⦋0⦌) y)
private abbrev shY := Subcomplex.lift LTopRepresentableSheaves.family.{u} family_range
private abbrev sh (x : L.{u}.op _⦋0⦌) := shY.app (op ⦋0⦌) x

private theorem evalRow (x : L.{u}.op _⦋0⦌) :
    smallY ≫ evalAtVertex x spaces.{u+1} = row x := by
  unfold row LTopRepresentableSheaves.family
  rw [← flipFamily_eval, flipFamily_flipFamily]

private theorem evalCol (y : L.{u} _⦋0⦌) :
    LTopRepresentableSheaves.family ≫ evalAtVertex y spaces.{u+1} = col y :=
  flipFamily_eval _ _

private theorem evalV {B C : SSet.{u}} (v : ((ihom B).obj C) _⦋0⦌) (x : B _⦋0⦌) :
    (evalAtVertex x C).app (op ⦋0⦌) v =
      ((functionSpaceVertexEquiv B C).symm v).app (op ⦋0⦌) x := by
  obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv B C).surjective v
  rw [Equiv.symm_apply_apply, evalAtVertex_app_functionSpaceVertexEquiv]

variable {X : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X) {T U : X _⦋0⦌}
private abbrev R (U : X _⦋0⦌) := res hX ⋙ evalLargeSheafπ₀ X U
private abbrev atSh (x : L.{u}.op _⦋0⦌) :=
  (lTopSheafRestriction hX ≫ (largeSheaves.{u} X).ι).app (op ⦋0⦌) (sh x)
private theorem atShEq (x : L.{u}.op _⦋0⦌) :
    functionSpaceVertexEquiv _ _ (etaleSliceFunctor hX ≫ row x) = atSh hX x := by
  unfold atSh
  rw [lTopSheafRestriction_ι, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [← functionSpaceVertexEquiv_pre, row, Equiv.apply_symm_apply]
  rfl

private abbrev valR (U : X _⦋0⦌) (x : L.{u}.op _⦋0⦌) :=
  (evalLargeSheaf X U).app (op ⦋0⦌) ((lTopSheafRestriction hX).app (op ⦋0⦌) (sh x))

private theorem valREq (U : X _⦋0⦌) (x : L.{u}.op _⦋0⦌) :
    valR hX U x = (row x).app (op ⦋0⦌) (sliceAt hX U) := by
  change (evalAtVertex (etaleSliceVertex U) spaces.{u+1}).app _ (atSh hX x) = _
  rw [← atShEq, evalAtVertex_app_functionSpaceVertexEquiv]
  rfl

private def readRow (U : X _⦋0⦌) (x : L.{u}.op _⦋0⦌) :
    (R hX U).obj (mk₀ (sh x)) ≃
      spacesπ₀.obj (mk₀ ((row x).app (op ⦋0⦌) (sliceAt hX U))) :=
  (spacesπ₀.mapIso (eqToIso (congrArg mk₀ (valREq hX U x)))).toEquiv

private theorem appHEq {C D : Type*} [Category* C] [Category* D]
    {F G F' G' : C ⥤ D} (hf : F = F') (hg : G = G')
    {n : F ⟶ G} {m : F' ⟶ G'} (h : HEq n m) (c : C) :
    HEq (n.app c) (m.app c) := by
  subst hf hg
  cases h
  rfl

private theorem mapSquare {C : Type*} [Category* C] (F : C ⥤ Type*)
    {a b c d : C} (f : a ⟶ b) (g : c ⟶ d) (i : a ⟶ c) (j : b ⟶ d)
    (p : F.obj a) (h : f ≫ j = i ≫ g) : F.map j (F.map f p) = F.map g (F.map i p) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← F.map_comp, ← F.map_comp, h]

private theorem specializeApp (a : testEdge T U) (x : L.{u}.op _⦋0⦌) :
    (specialize U a).app ((res hX).obj (mk₀ (sh x))) =
      spacesπ₀.map ((exists_natTrans_evalAtVertex (C := spaces.{u+1}) a).choose.app
        (mk₀ (atSh hX x))) := by
  unfold specialize
  let n := (exists_natTrans_evalAtVertex (C := spaces.{u+1}) a).choose
  let m := Functor.whiskerRight (Functor.whiskerLeft
    (mapHomotopyCategory (largeSheaves.{u} X).ι) n) spacesπ₀
  change _ = m.app ((res hX).obj (mk₀ (sh x)))
  apply eq_of_heq
  refine appHEq (by unfold evalLargeSheafπ₀ evalLargeSheaf; rw [hoComp])
    (by unfold evalLargeSheafπ₀ evalLargeSheaf; rw [hoComp]) ?_ _
  simp only [id_eq, eq_mpr_eq_cast]
  exact (cast_heq _ _).trans (cast_heq _ _)

/-- The chosen specialization uses the image of the very edge in the lifted opposite. -/
private theorem specializeRow (a : testEdge T U) (x : L.{u}.op _⦋0⦌)
    (p : (R hX T).obj (mk₀ (sh x))) :
    readRow hX U x ((specialize U a).app ((res hX).obj (mk₀ (sh x))) p) =
      spacesπ₀.map (homMk ((a.map (etaleSliceFunctor hX)).map (row x))) (readRow hX T x p) := by
  rw [specializeApp, (exists_natTrans_evalAtVertex (C := spaces.{u+1}) a).choose_spec
    _ _ (atShEq hX x)]
  change spacesπ₀.map (eqToHom (congrArg mk₀ (valREq hX U x))) _ =
    spacesπ₀.map (homMk ((a.map (etaleSliceFunctor hX)).map (row x))) (spacesπ₀.map (eqToHom (congrArg mk₀ (valREq hX T x))) p)
  refine mapSquare spacesπ₀ _ _ _ _ p ?_
  erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl


open SiteSheaves
private abbrev bigMap := up.map smallY.{u} ≫ presheavesValueLift L.{u}
private abbrev big (y : L.{u} _⦋0⦌) := bigMap.app (op ⦋0⦌) (ULift.up y)
private abbrev bigV (x y : L.{u} _⦋0⦌) :=
  (presheaves.vertexEquiv L (big y)).app (op ⦋0⦌) (printedYonedaEvaluationVertex x)
private abbrev cell (x y : L.{u} _⦋0⦌) :=
  (row (opObjEquiv.symm x)).app (op ⦋0⦌) y
private abbrev lifted (v : spaces.{u+1} _⦋0⦌) :=
  spacesValueUniverseLift.{u+1}.app (op ⦋0⦌) (ULift.up v)
private theorem cellCol (x y : L.{u} _⦋0⦌) :
    cell x y = (col y).app (op ⦋0⦌) (opObjEquiv.symm x) := by
  unfold cell
  rw [← evalRow]
  exact evalV _ _

private theorem bigFormula (y : L.{u} _⦋0⦌) :
    presheaves.vertexEquiv L (big y) = up.map (col y) ≫ spacesValueUniverseLift.{u+1} := by
  apply (presheaves.vertexEquiv L).eq_symm_apply.mp
  unfold presheaves.vertexEquiv
  erw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    ← presheavesValueLift_app_vertex (D := L), col, Equiv.apply_symm_apply]
  rfl

private theorem bigEq (x y : L.{u} _⦋0⦌) : bigV x y = lifted (cell x y) := by
  unfold bigV
  rw [bigFormula, cellCol]
  rfl

private abbrev largeJ := homotopyCategoryULiftUp.{u+3} L.{u} ⋙
  mapHomotopyCategory (printedYonedaEmbedding L.{u})
private abbrev largeK := homotopyCategoryULiftUp.{u+3} L.{u} ⋙ mapHomotopyCategory bigMap.{u}

/-- Use a single comparison of embeddings so that it commutes with
every classifier arrow on the evaluation side. -/
private def compareY : largeJ.{u} ≅ largeK.{u} := by
  let h : AreHomotopic bigMap.{u} (printedYonedaEmbedding L) :=
    isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding L isLocallySmallQuasicategory_LTop
  exact Functor.isoWhiskerLeft _ h.nonempty_mapHomotopyCategory_iso.some.symm

private def largeJff : largeJ.{u}.FullyFaithful := by
  let : (up.obj L.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves L.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (homotopyCategoryULiftEquivalence.{u+3} L).fullyFaithfulInverse.comp
    (printedYonedaEmbedding_isFullyFaithful L).ordinary.some

private def encodeBig (x y : L.{u} _⦋0⦌) :
    (mk₀ x ⟶ mk₀ y) ≃ spacesπ₀.obj (mk₀ (bigV x y)) :=
  largeJff.homEquiv.trans (((Iso.refl _).homCongr (compareY.app (mk₀ y))).trans
    (presheaves.yonedaClassEquiv x (big y)))

private theorem encodeBig_eq {x y : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ y) :
    encodeBig x y f = presheaves.yonedaClass
      (largeJ.map f ≫ compareY.hom.app (mk₀ y)) := by
  change presheaves.yonedaClass (𝟙 _ ≫ largeJ.map f ≫ compareY.hom.app (mk₀ y)) = _
  rw [Category.id_comp]

private theorem encodeBig_post {x y z : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ y) (a : Edge y z) :
    encodeBig x z (f ≫ homMk a) =
      spacesπ₀.map (homMk (presheaves.valueEdge ((uliftEdge a).map bigMap) x)) (encodeBig x y f) := by
  have h : largeJ.map (f ≫ homMk a) ≫ compareY.hom.app (mk₀ z) =
      (largeJ.map f ≫ compareY.hom.app (mk₀ y)) ≫ homMk ((uliftEdge a).map bigMap) := by
    rw [largeJ.map_comp, Category.assoc, compareY.hom.naturality, Category.assoc]
    have hm : largeK.map (homMk a) = homMk ((uliftEdge a).map bigMap) := by
      unfold largeK
      rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
      rfl
    rw [hm]
  rw [encodeBig_eq, encodeBig_eq, h, spacesπ₀_map_homMk]
  exact presheaves.yonedaClass_comp _ ((uliftEdge a).map bigMap)

private theorem encodeBig_pre {x y z : L.{u} _⦋0⦌} (a : Edge x y) (f : mk₀ y ⟶ mk₀ z) :
    encodeBig x z (homMk a ≫ f) =
      spacesπ₀.map (homMk (presheaves.restrictionEdge (big z) a)) (encodeBig y z f) := by
  have h : largeJ.map (homMk a ≫ f) ≫ compareY.hom.app (mk₀ z) =
      largeJ.map (homMk a) ≫ largeJ.map f ≫ compareY.hom.app (mk₀ z) := by
    rw [largeJ.map_comp, Category.assoc]
  rw [encodeBig_eq, encodeBig_eq, h, spacesπ₀_map_homMk]
  have hm : largeJ.map (homMk a) = homMk ((uliftEdge a).map (printedYonedaEmbedding L)) := by
    unfold largeJ
    rw [Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk]
    rfl
  rw [hm]
  let k := largeJ.map f ≫ compareY.hom.app (mk₀ z)
  exact presheaves.yonedaClass_yonedaEdge_comp (C := L) (F := big z) a k

private def lowerPoint {s : spaces.{u+2} _⦋0⦌} {t : spaces.{u+1} _⦋0⦌}
    (h : s = lifted t) : spacesπ₀.obj (mk₀ s) ≃ spacesπ₀.obj (mk₀ t) :=
  by
    subst s
    exact (liftComponents t).symm

private theorem lowerPoint_map {s s' : spaces.{u+2} _⦋0⦌} {t t' : spaces.{u+1} _⦋0⦌}
    (h : s = lifted t) (h' : s' = lifted t') (e : Edge s s') (a : Edge t t')
    (he : e.edge = ((uliftEdge a).map spacesValueUniverseLift).edge)
    (p : spacesπ₀.obj (mk₀ s)) :
    lowerPoint h' (spacesπ₀.map (homMk e) p) =
      spacesπ₀.map (homMk a) (lowerPoint h p) := by
  subst s s'
  have he' : e = (uliftEdge a).map spacesValueUniverseLift := Edge.ext he
  subst e
  exact downNat (homMk a) p

private theorem bigPostEdge (x : L.{u} _⦋0⦌) {y z : L.{u} _⦋0⦌} (a : Edge y z) :
    (presheaves.valueEdge ((uliftEdge a).map bigMap) x).edge =
      ((uliftEdge (a.map (row (opObjEquiv.symm x)))).map spacesValueUniverseLift).edge := by
  have h : bigMap ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u+2} =
      up.map (row (opObjEquiv.symm x)) ≫ spacesValueUniverseLift.{u+1} := by
    unfold bigMap
    rw [Category.assoc, presheavesValueLift_evalAtVertex, ← Category.assoc,
      ← Functor.map_comp, evalRow]
  change (bigMap ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u+2}).app
    (op ⦋1⦌) (ULift.up a.edge) = _
  rw [h]
  rfl

private def encode (x y : L.{u} _⦋0⦌) :
    (mk₀ x ⟶ mk₀ y) ≃ spacesπ₀.obj (mk₀ (cell x y)) :=
  (encodeBig x y).trans (lowerPoint (bigEq x y))

private theorem encode_post {x y z : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ y) (a : Edge y z) :
    encode x z (f ≫ homMk a) =
      spacesπ₀.map (homMk (a.map (row (opObjEquiv.symm x)))) (encode x y f) := by
  simp only [encode, Equiv.trans_apply, encodeBig_post]
  exact lowerPoint_map _ _ _ _ (bigPostEdge x a) _

private abbrev revV (x : L.{u} _⦋0⦌) : L.{u}.op _⦋0⦌ := opObjEquiv.symm x
private abbrev objY (x : L.{u} _⦋0⦌) := sh (revV x)

private theorem restrictedEq (x : L.{u} _⦋0⦌) (U : X _⦋0⦌) :
    bigV x (sliceAt hX U) = lifted (valR hX U (revV x)) :=
  (bigEq _ _).trans (congrArg lifted (valREq hX U (revV x)).symm)

/-- Interpret a map x → C(U) as a component of the restriction of e_x at U. -/
private def encodeR (x : L.{u} _⦋0⦌) (U : X _⦋0⦌) :
    (mk₀ x ⟶ mk₀ (sliceAt hX U)) ≃ (R hX U).obj (mk₀ (objY x)) :=
  (encodeBig x (sliceAt hX U)).trans (lowerPoint (restrictedEq hX x U))

private theorem lowerPoint_trans {s : spaces.{u+2} _⦋0⦌} {t t' : spaces.{u+1} _⦋0⦌}
    (h : s = lifted t) (h' : s = lifted t') (e : t = t') (p : spacesπ₀.obj (mk₀ s)) :
    spacesπ₀.map (eqToHom (congrArg mk₀ e)) (lowerPoint h p) = lowerPoint h' p := by
  subst e
  rw [eqToHom_refl, spacesπ₀.map_id]
  rfl

private theorem read_encodeR {x : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ (sliceAt hX U)) :
    readRow hX U (revV x) (encodeR hX x U f) = encode x (sliceAt hX U) f :=
  lowerPoint_trans (restrictedEq hX x U) (bigEq x _) (valREq hX U _) _

private theorem encodeR_post {x : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ (sliceAt hX T))
    (a : testEdge T U) :
    encodeR hX x U (f ≫ homMk (a.map (etaleSliceFunctor hX))) =
      (specialize U a).app ((res hX).obj (mk₀ (objY x))) (encodeR hX x T f) := by
  apply (readRow hX U (revV x)).injective
  rw [read_encodeR, specializeRow, read_encodeR, encode_post]
  rfl

private theorem restrictCol (U : X _⦋0⦌) :
    shY ≫ lTopSheafRestriction hX ≫ evalLargeSheaf X U = col (sliceAt hX U) := by
  rw [lTopSheafRestriction_comp_evalLargeSheaf, ← Category.assoc]
  exact evalCol _

private theorem bigPreEdge {x y : L.{u} _⦋0⦌} (a : Edge x y) (U : X _⦋0⦌) :
    (presheaves.restrictionEdge (big (sliceAt hX U)) a).edge =
      ((uliftEdge ((((opEdge a).map shY).map (lTopSheafRestriction hX)).map
        (evalLargeSheaf X U))).map spacesValueUniverseLift).edge := by
  have h := bigFormula (sliceAt hX U)
  rw [← restrictCol hX U] at h
  change (presheaves.vertexEquiv L (big (sliceAt hX U))).app (op ⦋1⦌)
    (ULift.up (opEdge a).edge) = _
  rw [h]
  rfl

private theorem encodeR_pre {x y : L.{u} _⦋0⦌} (a : Edge x y)
    (f : mk₀ y ⟶ mk₀ (sliceAt hX U)) :
    encodeR hX x U (homMk a ≫ f) =
      (R hX U).map (homMk ((opEdge a).map shY)) (encodeR hX y U f) := by
  simp only [encodeR, Equiv.trans_apply, encodeBig_pre]
  exact lowerPoint_map (restrictedEq hX y U) (restrictedEq hX x U) _ _ (bigPreEdge hX a U) _

private theorem shYff : SimplicialMap.IsFullyFaithful shY.{u} := by
  let : A.{u}.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : L.{u}.op.Quasicategory := quasicategory_op
  apply CompactlyGeneratedLocalization.isFullyFaithful_of_comp_right (g := lTopSheaves.{u}.ι)
  · unfold lTopSheaves UniversalToposSheafMorphisms.sheavesOnLTop
    apply isFullyFaithful_fullSubcategory_ι
  · exact family_ff

private def contraY (x y : L.{u} _⦋0⦌) :
    (mk₀ x ⟶ mk₀ y) ≃ (mk₀ (objY y) ⟶ mk₀ (objY x)) := by
  let : L.{u}.op.Quasicategory := quasicategory_op
  exact (ToposShape.opHomEquiv _ _).trans shYff.ordinary.some.homEquiv

private theorem contraY_edge {x y : L.{u} _⦋0⦌} (a : Edge x y) :
    contraY x y (homMk a) = homMk ((opEdge a).map shY) := by
  change (mapHomotopyCategory shY).map (ToposShape.opHomEquiv x y (homMk a)) = _
  rw [ToposShape.opHomEquiv_homMk, mapHomotopyCategory_map_homMk]

private theorem encodeR_comp {x y : L.{u} _⦋0⦌} (a : mk₀ x ⟶ mk₀ y)
    (f : mk₀ y ⟶ mk₀ (sliceAt hX U)) :
    encodeR hX x U (a ≫ f) =
      (R hX U).map (contraY x y a) (encodeR hX y U f) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
  rw [contraY_edge, encodeR_pre]
  rfl

private theorem endIso {C : Type*} [Category* C] {c : C} (f : c ⟶ c)
    (h : Function.Bijective (fun g : c ⟶ c ↦ f ≫ g)) : IsIso f := by
  obtain ⟨g, hg⟩ := h.2 (𝟙 c)
  change f ≫ g = 𝟙 c at hg
  refine ⟨g, hg, h.1 ?_⟩
  change f ≫ g ≫ f = f ≫ 𝟙 c
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- Compare the chosen universal element with the component of an isomorphism.
It suffices to restrict the representing bijection to endomorphisms. -/
private theorem adjustChoice {x : L.{u} _⦋0⦌}
    (Z : (R hX U).CorepresentableBy (mk₀ (objY x)))
    (i : mk₀ x ≅ mk₀ (sliceAt hX U)) :
    ∃ b : mk₀ (objY x) ≅ mk₀ (objY x), Z.homEquiv b.hom = encodeR hX x U i.hom := by
  let b := Z.homEquiv.symm (encodeR hX x U i.hom)
  have hb : Z.homEquiv b = encodeR hX x U i.hom := Z.homEquiv.apply_symm_apply _
  let E := (contraY x x).symm.trans (((Iso.refl _).homCongr i).trans
    ((encodeR hX x U).trans Z.homEquiv.symm))
  have he : (fun g : mk₀ (objY x) ⟶ mk₀ (objY x) ↦ b ≫ g) = E := by
    funext g
    obtain ⟨a, rfl⟩ := (contraY x x).surjective g
    apply Z.homEquiv.injective
    rw [Z.homEquiv_comp, hb, ← encodeR_comp]
    change _ = Z.homEquiv (Z.homEquiv.symm (encodeR hX x U
      (𝟙 _ ≫ (contraY x x).symm (contraY x x a) ≫ i.hom)))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Category.id_comp]
  have : IsIso b := endIso b (he.symm ▸ E.bijective)
  exact ⟨asIso b, hb⟩

private abbrev indexOf := opObjEquiv (X := L.{u})
  (rTopToLTopOp.app (op ⦋0⦌) (rTopVertexOf hX))
private abbrev overIndex (U : X _⦋0⦌) :=
  indexOf (isInfinityTopos_simplicialOvercategory hX U)

private def projectionInL (U : X _⦋0⦌) : Edge (indexOf hX) (overIndex hX U) := by
  let e := inverseImageOp (sliceProjection hX U)
  exact ⟨opObjEquiv e.edge, by
    change L.δ 1 (opObjEquiv e.edge) = indexOf hX
    rw [SSet.δ_opObjEquiv, show (1 : Fin 2).rev = 0 from rfl]
    exact congrArg opObjEquiv e.tgt_eq, by
    change L.δ 0 (opObjEquiv e.edge) = overIndex hX U
    rw [SSet.δ_opObjEquiv, show (0 : Fin 2).rev = 1 from rfl]
    exact congrArg opObjEquiv e.src_eq⟩

private theorem projectionInL_edge (U : X _⦋0⦌) :
    (projectionInL hX U).edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge := by
  change opObjEquiv (SSet.yonedaEquiv (opEdgeMap (sliceProjection hX U).lTopEdge)) = _
  rw [opEdgeMap, LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]

private theorem projectionInL_map (U : X _⦋0⦌) :
    contraY _ _ (homMk (projectionInL hX U)) = homMk (directProjection hX U) := by
  rw [contraY_edge]
  congr 1

variable (ht : IsFinal X T)

private abbrev chosenLeg (U : X _⦋0⦌) :=
  ((testArrow hX U ht).some.map (etaleSliceFunctor hX))

private theorem reindexLeg {C : SSet.{u}} {x x' y y' t v : C _⦋0⦌}
    (e : x = x') (d : y = y') (p : Edge x y) (a : Edge t v)
    (i : mk₀ x' ≅ mk₀ t) (j : mk₀ v ≅ mk₀ y')
    (h : i.hom ≫ homMk a ≫ j.hom = homMk (p.ofEq e d)) :
    (eqToIso (congrArg mk₀ e) ≪≫ i).hom ≫ homMk a ≫
      (j ≪≫ (eqToIso (congrArg mk₀ d)).symm).hom = homMk p := by
  subst x' y'
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  exact h

private abbrev actualOver (U : X _⦋0⦌) :=
  lTopVertexOf (isInfinityTopos_simplicialOvercategory hX U)

private def actualProjection (U : X _⦋0⦌) : Edge (lTopVertexOf hX) (actualOver hX U) :=
  (projectionInL hX U).ofEq (representedIndex hX)
    (representedIndex (isInfinityTopos_simplicialOvercategory hX U))

private theorem actualProjection_edge (U : X _⦋0⦌) :
    (actualProjection hX U).edge = SSet.yonedaEquiv (sliceProjection hX U).lTopEdge :=
  projectionInL_edge hX U

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end

section
open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.EtaleRepresentabilityTransport
open HigherToposTheory.EtaleRepresentabilityClassifier
open HigherToposTheory.EtaleRepresentabilityAssembly
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.EtaleGroupoidResolution
open HigherToposTheory.RepresentableToposSheaves
open HigherToposTheory.SiteSheaves
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.EtaleRepresentabilityAssembly
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "mk₀" => SSet.HomotopyCategory.mk

/-! HTT 6.3.5.25, p. 630: extend `encodeR_pre` and `encodeR_comp` from slice
evaluations to arbitrary target `z : L.{u} _⦋0⦌`, generalizing `bigPreEdge`
using `evalCol`, `encodeBig_pre`, `lowerPoint_map`, and `contraY`, and apply
to `directProjection`. -/

private abbrev evalSh (z : L.{u} _⦋0⦌) :
    (lTopSheaves.{u} : SSet.{u+2}) ⟶ spaces.{u+1} :=
  lTopSheaves.{u}.ι ≫ evalAtVertex z spaces.{u+1}

private abbrev evalShπ₀ (z : L.{u} _⦋0⦌) :=
  mapHomotopyCategory (evalSh z) ⋙ spacesπ₀

private abbrev valAt (z x : L.{u} _⦋0⦌) :=
  (evalSh z).app (op ⦋0⦌) (objY x)

private theorem valAt_eq (x z : L.{u} _⦋0⦌) :
    valAt z x = cell x z :=
  evalV (LTopRepresentableSheaves.family.app (op ⦋0⦌) (revV x)) z

private theorem evalAtEq (x z : L.{u} _⦋0⦌) :
    bigV x z = lifted (valAt z x) :=
  (bigEq x z).trans (congrArg lifted (valAt_eq x z).symm)

private def readEval (x z : L.{u} _⦋0⦌) :
    (evalShπ₀ z).obj (mk₀ (objY x)) ≃ spacesπ₀.obj (mk₀ (cell x z)) :=
  (spacesπ₀.mapIso (eqToIso (congrArg mk₀ (valAt_eq x z)))).toEquiv

private def encodeAt (x z : L.{u} _⦋0⦌) :
    (mk₀ x ⟶ mk₀ z) ≃ (evalShπ₀ z).obj (mk₀ (objY x)) :=
  (encodeBig x z).trans (lowerPoint (evalAtEq x z))

private theorem read_encodeAt {x z : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ z) :
    readEval x z (encodeAt x z f) = encode x z f :=
  lowerPoint_trans (evalAtEq x z) (bigEq x z) (valAt_eq x z) _

private theorem encodeAt_eq_symm_read {x z : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ z) :
    encodeAt x z f = (readEval x z).symm (encode x z f) := by
  rw [← read_encodeAt, Equiv.symm_apply_apply]

private theorem shY_evalSh (z : L.{u} _⦋0⦌) :
    shY ≫ evalSh z = col z := by
  unfold evalSh shY
  rw [← Category.assoc, Subcomplex.lift_ι]
  exact evalCol z

private theorem bigPreEdge_at {x y : L.{u} _⦋0⦌} (a : Edge x y) (z : L.{u} _⦋0⦌) :
    (presheaves.restrictionEdge (big z) a).edge =
      ((uliftEdge (((opEdge a).map shY).map (evalSh z))).map
        spacesValueUniverseLift).edge := by
  have h := bigFormula z
  rw [← shY_evalSh z] at h
  change (presheaves.vertexEquiv L (big z)).app (op ⦋1⦌) (ULift.up (opEdge a).edge) = _
  rw [h]
  rfl

private theorem evalShπ₀_map_homMk {F G : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
    (e : Edge F G) (z : L.{u} _⦋0⦌) :
    (evalShπ₀ z).map (homMk e) =
      spacesπ₀.map (homMk (e.map (evalSh z))) := by
  unfold evalShπ₀
  rw [Functor.comp_map, mapHomotopyCategory_map_homMk]

private theorem evalShπ₀_map_homMk_split {F G : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
    (e : Edge F G) (z : L.{u} _⦋0⦌) :
    (evalShπ₀ z).map (homMk e) =
      spacesπ₀.map (homMk ((e.map lTopSheaves.{u}.ι).map (evalAtVertex z spaces.{u+1}))) := by
  rw [evalShπ₀_map_homMk]
  rfl

private theorem evalShπ₀_map {F G : (lTopSheaves.{u} : SSet.{u+2}) _⦋0⦌}
    (k : mk₀ F ⟶ mk₀ G) (z : L.{u} _⦋0⦌) :
    (evalShπ₀ z).map k =
      spacesπ₀.map ((mapHomotopyCategory (evalAtVertex z spaces.{u+1})).map
        ((mapHomotopyCategory lTopSheaves.{u}.ι).map k)) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom k
  rw [evalShπ₀_map_homMk_split, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]

/-- Precomposition by an edge `a : Edge x y` in `LTop` corresponds under `encodeAt`
to evaluation at arbitrary `z` of `(opEdge a).map shY`. -/
private theorem encodeAt_pre {x y z : L.{u} _⦋0⦌} (a : Edge x y)
    (f : mk₀ y ⟶ mk₀ z) :
    encodeAt x z (homMk a ≫ f) =
      (evalShπ₀ z).map (homMk ((opEdge a).map shY)) (encodeAt y z f) := by
  rw [evalShπ₀_map_homMk]
  simp only [encodeAt, Equiv.trans_apply, encodeBig_pre]
  exact lowerPoint_map (evalAtEq y z) (evalAtEq x z) _ _ (bigPreEdge_at a z) _

/-- Precomposition by any homotopy-category morphism `a : mk₀ x ⟶ mk₀ y`
corresponds under `encodeAt` to evaluation at arbitrary `z` of `contraY x y a`. -/
private theorem encodeAt_comp {x y z : L.{u} _⦋0⦌} (a : mk₀ x ⟶ mk₀ y)
    (f : mk₀ y ⟶ mk₀ z) :
    encodeAt x z (a ≫ f) =
      (evalShπ₀ z).map (contraY x y a) (encodeAt y z f) := by
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
  rw [contraY_edge, encodeAt_pre]
  rfl

/-- Direct `encode` form of precomposition by an edge `a : Edge x y`, using
`encodeBig_pre` and `lowerPoint_map` with `bigPreEdge_at`. -/
private theorem encode_pre_edge {x y z : L.{u} _⦋0⦌} (a : Edge x y)
    (f : mk₀ y ⟶ mk₀ z) :
    encode x z (homMk a ≫ f) =
      spacesπ₀.map (homMk ((((opEdge a).map shY).map (evalSh z)).ofEq
        (valAt_eq y z) (valAt_eq x z))) (encode y z f) := by
  simp only [encode, Equiv.trans_apply, encodeBig_pre]
  exact lowerPoint_map (bigEq y z) (bigEq x z) _
    ((((opEdge a).map shY).map (evalSh z)).ofEq (valAt_eq y z) (valAt_eq x z))
    (bigPreEdge_at a z) _

/-- `encode` form of precomposition by an edge `a : Edge x y`, expressed via
`homMk ((opEdge a).map shY)` and `evalShπ₀ z`. -/
private theorem encode_pre {x y z : L.{u} _⦋0⦌} (a : Edge x y)
    (f : mk₀ y ⟶ mk₀ z) :
    encode x z (homMk a ≫ f) =
      readEval x z ((evalShπ₀ z).map (homMk ((opEdge a).map shY))
        ((readEval y z).symm (encode y z f))) := by
  rw [← read_encodeAt, ← encodeAt_eq_symm_read, encodeAt_pre]

/-- `encode` form of precomposition by any morphism `a : mk₀ x ⟶ mk₀ y` via `contraY`. -/
private theorem encode_comp {x y z : L.{u} _⦋0⦌} (a : mk₀ x ⟶ mk₀ y)
    (f : mk₀ y ⟶ mk₀ z) :
    encode x z (a ≫ f) =
      readEval x z ((evalShπ₀ z).map (contraY x y a)
        ((readEval y z).symm (encode y z f))) := by
  rw [← read_encodeAt, ← encodeAt_eq_symm_read, encodeAt_comp]

/-- Postcomposition by an edge `b : Edge y z` under `encodeAt` is `pointAction`. -/
private theorem encodeAt_post {x y z : L.{u} _⦋0⦌} (f : mk₀ x ⟶ mk₀ y) (b : Edge y z) :
    encodeAt x z (f ≫ homMk b) =
      spacesπ₀.map (homMk (pointAction (objY x).val b)) (encodeAt x y f) := by
  have hEdge : (presheaves.valueEdge ((uliftEdge b).map bigMap) x).edge =
      ((uliftEdge (pointAction (objY x).val b)).map spacesValueUniverseLift).edge :=
    bigPostEdge x b
  simp only [encodeAt, Equiv.trans_apply, encodeBig_post]
  exact lowerPoint_map (evalAtEq x y) (evalAtEq x z) _ _ hEdge _

end
end HigherToposTheory.EtaleRepresentabilityAssembly

end
