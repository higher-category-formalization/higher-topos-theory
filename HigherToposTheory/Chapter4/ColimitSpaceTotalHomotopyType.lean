module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# The homotopy type of the total space of a classified diagram

For a specified colimit cone of small spaces, the two inclusions into the
total space over the cone compare its apex fibre with the total space
over the base. Pullback pasting identifies the apex fibre of the canonical
classifier with the pointed fibre at the apex space. Comparisons of left
fibrations over the original index then give
[HTT Corollary 3.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=239)
in the Kan model of the homotopy category of spaces.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {K : SSet.{u + 1}}

/-- The Kan complex at the apex of the cone, lifted to the universe of the
canonical classifier's total space. -/
abbrev liftedColimitApex (q : simplicialRightCone K ⟶ spaces.{u}) : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (colimitConeApex (K := K) q)).obj

private def pointedConeApexFiberIso (q : simplicialRightCone K ⟶ spaces.{u}) :
    pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K) ≅
      pointedSpaceFiber (colimitConeApex (K := K) q) := by
  let p := pointedSpacesProjection.{u}
  let a := simplicialRightConePoint.app K
  exact pullbackLeftPullbackSndIso p q a ≪≫ pullbackSymmetry p (a ≫ q) ≪≫
    eqToIso (congrArg (fun t : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} ↦ pullback t p)
      (colimitConeApex_const (K := K) q).symm)

/-- The lifted apex space maps to the actual apex fibre by the pointed
fibre comparison and pullback pasting. -/
def liftedColimitApexToConeFiber (q : simplicialRightCone K ⟶ spaces.{u}) :
    liftedColimitApex q ⟶
      pullback (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K) := by
  let y := colimitConeApex (K := K) q
  exact liftedSpaceToPointedFiber (spaces.vertexEquiv y) ≫
    eqToHom (congrArg pointedSpaceFiber (spaces.ofKan_vertexEquiv y)) ≫ (pointedConeApexFiberIso q).inv

private theorem isIso_liftedColimitApexToConeFiber (q : simplicialRightCone K ⟶ spaces.{u}) :
    IsIso (toKanHomotopyCategory.map (liftedColimitApexToConeFiber q)) := by
  let y := colimitConeApex (K := K) q
  have : IsIso (toKanHomotopyCategory.map (liftedSpaceToPointedFiber (spaces.vertexEquiv y))) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (liftedSpaceToPointedFiber_inverse (spaces.vertexEquiv y)))
  rw [liftedColimitApexToConeFiber, Functor.map_comp, Functor.map_comp]
  infer_instance

private theorem canonicalPointedCone_leftFibration (q : simplicialRightCone K ⟶ spaces.{u}) :
    leftFibrations (pullback.snd pointedSpacesProjection q) :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection q)
    leftFibrations_pointedSpacesProjection

/-- When the cone's base inclusion gives a geometric weak equivalence, the
lifted apex and the total space over the diagram are isomorphic in the Kan
homotopy category. -/
def pointedApexTotalIso_of_geometric (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K))) :
    toKanHomotopyCategory.obj (liftedColimitApex q) ≅
      toKanHomotopyCategory.obj (pullback pointedSpacesProjection
        (simplicialRightConeDiagram.app K ≫ q)) := by
  let L := toKanHomotopyCategory.{u + 1}
  have : IsIso (L.map (liftedColimitApexToConeFiber q)) := isIso_liftedColimitApexToConeFiber q
  exact asIso (L.map (liftedColimitApexToConeFiber q)) ≪≫
    rightConeApexBaseIso (pullback.snd pointedSpacesProjection q) (canonicalPointedCone_leftFibration q) h ≪≫
    L.mapIso (pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConeDiagram.app K))

/-- In the Kan homotopy category the colimit space is isomorphic to the
total space of the canonical left fibration over the restricted diagram. -/
def pointedColimitApexTotalIso [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) :
    toKanHomotopyCategory.obj (liftedColimitApex q) ≅
      toKanHomotopyCategory.obj (pullback pointedSpacesProjection
        (simplicialRightConeDiagram.app K ≫ q)) :=
  pointedApexTotalIso_of_geometric q (geometric_pointedBaseInclusion_of_isColimitDiagram q hq)

/-- The comparison is induced by the actual apex and base inclusions into
the total space over the cone. -/
theorem pointedApexTotalIso_of_geometric_hom_comp (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K))) :
    (pointedApexTotalIso_of_geometric q h).hom ≫ toKanHomotopyCategory.map
      ((pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConeDiagram.app K)).inv ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) =
    toKanHomotopyCategory.map (liftedColimitApexToConeFiber q ≫
      pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K)) := by
  simp only [pointedApexTotalIso_of_geometric, Iso.trans_hom, asIso_hom, Functor.map_comp, Category.assoc,
    ← Functor.mapIso_inv, Iso.hom_inv_id_assoc, rightConeApexBaseIso_hom_comp]

/-- The comparison is induced by the actual apex and base inclusions into
the total space over the cone. -/
theorem pointedColimitApexTotalIso_hom_comp [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) :
    (pointedColimitApexTotalIso q hq).hom ≫ toKanHomotopyCategory.map
      ((pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConeDiagram.app K)).inv ≫
        pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) =
    toKanHomotopyCategory.map (liftedColimitApexToConeFiber q ≫
      pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app K)) :=
  pointedApexTotalIso_of_geometric_hom_comp q (geometric_pointedBaseInclusion_of_isColimitDiagram q hq)

/-- The pointed-spaces classifier restricted to the base diagram. -/
abbrev pointedColimitDiagramProjection (q : simplicialRightCone K ⟶ spaces.{u}) :=
  pullback.snd pointedSpacesProjection (simplicialRightConeDiagram.app K ≫ q)

private theorem isIso_classifiedRepresentativeMap (q : simplicialRightCone K ⟶ spaces.{u}) {P : Over K}
    (f : P ⟶ Over.mk (pointedColimitDiagramProjection q)) (hf : covariantHEquivalences K f) :
    IsIso (toKanHomotopyCategory.map f.left) :=
  isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection _)
        leftFibrations_pointedSpacesProjection) hf)

/-- With the geometric test and a chosen classifier comparison, the
lifted apex represents the total space of the supplied fibration. -/
def classifiedApexTotalIso_of_geometric (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)))
    {P : Over K} (f : P ⟶ Over.mk (pointedColimitDiagramProjection q)) (hf : covariantHEquivalences K f) :
    toKanHomotopyCategory.obj (liftedColimitApex q) ≅ toKanHomotopyCategory.obj P.left := by
  have := isIso_classifiedRepresentativeMap q f hf
  exact pointedApexTotalIso_of_geometric q h ≪≫ (asIso (toKanHomotopyCategory.map f.left)).symm

@[reassoc]
theorem classifiedApexTotalIso_of_geometric_hom_comp (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)))
    {P : Over K} (f : P ⟶ Over.mk (pointedColimitDiagramProjection q)) (hf : covariantHEquivalences K f) :
    (classifiedApexTotalIso_of_geometric q h f hf).hom ≫ toKanHomotopyCategory.map f.left =
      (pointedApexTotalIso_of_geometric q h).hom := by
  simp [classifiedApexTotalIso_of_geometric]

/-- The geometric comparison is natural in maps of supplied representatives
that commute with their chosen classifier comparisons. -/
theorem classifiedApexTotalIso_of_geometric_naturality (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)))
    {P Q : Over K}
    {f : P ⟶ Over.mk (pointedColimitDiagramProjection q)} {g : Q ⟶ Over.mk (pointedColimitDiagramProjection q)}
    (hf : covariantHEquivalences K f) (hg : covariantHEquivalences K g)
    (a : P ⟶ Q) (ha : a ≫ g = f) :
    (classifiedApexTotalIso_of_geometric q h f hf).hom ≫ toKanHomotopyCategory.map a.left =
      (classifiedApexTotalIso_of_geometric q h g hg).hom := by
  let L := toKanHomotopyCategory.{u + 1}
  have := isIso_classifiedRepresentativeMap q g hg
  apply (cancel_mono (L.map g.left)).1
  rw [Category.assoc, ← L.map_comp, ← Over.comp_left, ha, classifiedApexTotalIso_of_geometric_hom_comp,
    classifiedApexTotalIso_of_geometric_hom_comp]

/-- A chosen comparison with the canonical classifier identifies the colimit
space with the total space of the supplied left fibration over the index. -/
def classifiedColimitApexTotalIso [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) {P : Over K}
    (f : P ⟶ Over.mk (pointedColimitDiagramProjection q)) (hf : covariantHEquivalences K f) :
    toKanHomotopyCategory.obj (liftedColimitApex q) ≅ toKanHomotopyCategory.obj P.left :=
  classifiedApexTotalIso_of_geometric q (geometric_pointedBaseInclusion_of_isColimitDiagram q hq) f hf

@[reassoc]
theorem classifiedColimitApexTotalIso_hom_comp [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) {P : Over K}
    (f : P ⟶ Over.mk (pointedColimitDiagramProjection q)) (hf : covariantHEquivalences K f) :
    (classifiedColimitApexTotalIso q hq f hf).hom ≫ toKanHomotopyCategory.map f.left =
      (pointedColimitApexTotalIso q hq).hom :=
  classifiedApexTotalIso_of_geometric_hom_comp q
    (geometric_pointedBaseInclusion_of_isColimitDiagram q hq) f hf

/-- The induced isomorphism commutes with maps of supplied representatives
which commute with their comparisons to the same canonical left fibration. -/
theorem classifiedColimitApexTotalIso_naturality [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) {P Q : Over K}
    {f : P ⟶ Over.mk (pointedColimitDiagramProjection q)} {g : Q ⟶ Over.mk (pointedColimitDiagramProjection q)}
    (hf : covariantHEquivalences K f) (hg : covariantHEquivalences K g)
    (a : P ⟶ Q) (ha : a ≫ g = f) :
    (classifiedColimitApexTotalIso q hq f hf).hom ≫ toKanHomotopyCategory.map a.left =
      (classifiedColimitApexTotalIso q hq g hg).hom :=
  classifiedApexTotalIso_of_geometric_naturality q
    (geometric_pointedBaseInclusion_of_isColimitDiagram q hq) hf hg a ha

/-- HTT Corollary 3.3.4.6 for a small index. A classified left fibration has
the homotopy type of the colimit space, using a zigzag of comparisons over
the original diagram as the classification input. -/
theorem nonempty_classifiedColimitApexTotalIso [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ spaces.{u}) (hq : IsColimitDiagram q) (P : Over K)
    (classified : LeftFibrationCovariantZigzag P (Over.mk (pointedColimitDiagramProjection q))) :
    Nonempty (toKanHomotopyCategory.obj P.left ≅ toKanHomotopyCategory.obj (liftedColimitApex q)) := by
  obtain ⟨e⟩ := classified.nonempty_totalIso
  exact ⟨e ≪≫ (pointedColimitApexTotalIso q hq).symm⟩

end

end HigherToposTheory
