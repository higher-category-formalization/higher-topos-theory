module

public import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
public import HigherToposTheory.Chapter4.NativeClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.LocalizedKanMaps

/-!
# The native homotopy type of the total space of a classified diagram

[HTT Corollary 3.3.4.6, April 2017, printed p. 221](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=239).
The index and total space live in the working universe of the Kan
complexes. The classifier and its pointed pullbacks live one universe
higher. The actual ambient apex and base inclusions give the comparison,
which descends to the Kan homotopy category in the working universe.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem exists_nativeKanMap {X Y : SSet.{u}} [Y.KanComplex]
    (a : toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u + 1, u}).obj X) ⟶ toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u + 1, u}).obj Y)) :
    ∃ f : X ⟶ Y, toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map f) = a := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj Y).KanComplex := (kanComplex_ulift_iff Y).2 inferInstance
  obtain ⟨g, hg⟩ :=
    surjective_map_into_kan_of_geometric_localization toKanHomotopyCategory a
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  exact ⟨ff.preimage g, (congrArg toKanHomotopyCategory.map (ff.map_preimage g)).trans hg⟩

private theorem nativeKanMap_eq_of_lift {X Y : SSet.{u}} [Y.KanComplex] {f g : X ⟶ Y}
    (e : toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map f) = toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map g)) :
    toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj Y).KanComplex := (kanComplex_ulift_iff Y).2 inferInstance
  apply (toKanHomotopyCategory_map_eq_iff_homotopy f g).2
  exact (homotopy_ulift_iff f g).1 ((toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 e)

variable {K E F : SSet.{u}}

/-- A cone on the universe lift of the original indexing simplicial set. -/
abbrev NativeSpacesCone (K : SSet.{u}) := simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ spaces.{u}

/-- The actual Kan complex represented by the apex of the supplied cone. -/
abbrev nativeColimitApex (q : NativeSpacesCone K) : SSet.{u} :=
  (spaces.vertexEquiv (colimitConeApex q)).obj

/-- The chosen comparison from the lift of the original left fibration to the
actual pointed classifier restricted to the original diagram. -/
abbrev NativeColimitClassifierComparison (q : NativeSpacesCone K) (p : E ⟶ K) :=
  Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ⟶ Over.mk (pointedColimitDiagramProjection q)

scoped instance small_nativeIndex (K : SSet.{u}) :
    FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj K) :=
  fun d ↦ small_of_injective (ULift.down_injective :
    Function.Injective (ULift.down : ULift.{u + 1} (K.obj d) → K.obj d))

private theorem nativeColimitApex_kan (q : NativeSpacesCone K) :
    (nativeColimitApex q).KanComplex :=
  (spaces.vertexEquiv (colimitConeApex q)).property

/-- The ambient comparison admits an actual simplicial representative from
the original total space to the original Kan complex at the apex. -/
def nativeClassifiedColimitTotalToApex (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    {p : E ⟶ K} (f : NativeColimitClassifierComparison q p)
    (hf : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) f) : E ⟶ nativeColimitApex q := by
  exact Classical.choose (@exists_nativeKanMap E (nativeColimitApex q) (nativeColimitApex_kan q)
    (classifiedColimitApexTotalIso q hq f hf).inv)

/-- The representative gives precisely the inverse ambient comparison
induced by the two inclusions into the pointed pullback over the cone. -/
theorem nativeClassifiedColimitTotalToApex_lift (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    {p : E ⟶ K} (f : NativeColimitClassifierComparison q p)
    (hf : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) f) :
    toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map (nativeClassifiedColimitTotalToApex q hq f hf)) =
      (classifiedColimitApexTotalIso q hq f hf).inv := by
  exact Classical.choose_spec
    (@exists_nativeKanMap E (nativeColimitApex q) (nativeColimitApex_kan q)
      (classifiedColimitApexTotalIso q hq f hf).inv)

/-- With a chosen classifier comparison, the original total space and the
actual apex space have the same homotopy type in the working universe. -/
def nativeClassifiedColimitTotalIso (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    {p : E ⟶ K} (f : NativeColimitClassifierComparison q p)
    (hf : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) f) :
    toKanHomotopyCategory.obj E ≅ toKanHomotopyCategory.obj (nativeColimitApex q) := by
  let m := nativeClassifiedColimitTotalToApex q hq f hf
  have hm : IsIso (toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map m)) := by
    rw [show m = nativeClassifiedColimitTotalToApex q hq f hf from rfl,
      nativeClassifiedColimitTotalToApex_lift q hq f hf]
    infer_instance
  have h : simplicialGeometricWeakEquivalences m :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff m).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 hm)
  let : IsIso (toKanHomotopyCategory.map _) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h
  exact asIso (toKanHomotopyCategory.map m)

/-- The native comparison commutes with maps of representatives respecting
their original classifier comparisons. -/
theorem nativeClassifiedColimitTotalIso_naturality (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    {p : E ⟶ K} {r : F ⟶ K} {f : NativeColimitClassifierComparison q p}
    {g : NativeColimitClassifierComparison q r}
    (hf : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) f) (hg : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) g)
    (a : E ⟶ F) (ha : (SSet.uliftFunctor.{u + 1, u}).map a ≫ g.left = f.left) :
    toKanHomotopyCategory.map a ≫ (nativeClassifiedColimitTotalIso q hq g hg).hom =
      (nativeClassifiedColimitTotalIso q hq f hf).hom := by
  change toKanHomotopyCategory.map a ≫
      toKanHomotopyCategory.map (nativeClassifiedColimitTotalToApex q hq g hg) =
    toKanHomotopyCategory.map (nativeClassifiedColimitTotalToApex q hq f hf)
  rw [← Functor.map_comp]
  apply @nativeKanMap_eq_of_lift E (nativeColimitApex q) (nativeColimitApex_kan q)
  rw [Functor.map_comp, Functor.map_comp,
    nativeClassifiedColimitTotalToApex_lift q hq g hg,
    nativeClassifiedColimitTotalToApex_lift q hq f hf]
  let b : Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p) ⟶ Over.mk ((SSet.uliftFunctor.{u + 1, u}).map r) :=
    Over.homMk ((SSet.uliftFunctor.{u + 1, u}).map a) (by rw [← Over.w g, ← Category.assoc, ha, Over.w f])
  have hb : b ≫ g = f := Over.OverMorphism.ext ha
  have h := classifiedColimitApexTotalIso_naturality q hq hf hg b hb
  change (classifiedColimitApexTotalIso q hq f hf).hom ≫
      toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map a) = (classifiedColimitApexTotalIso q hq g hg).hom at h
  apply (cancel_mono (classifiedColimitApexTotalIso q hq g hg).hom).1
  simp only [Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id]
  rw [← h, Iso.inv_hom_id_assoc]

/-- After lifting, the native representative identifies the actual
inclusions of the base total and the apex fiber into the pointed cone total. -/
theorem nativeClassifiedColimitTotalToApex_lift_hom_comp
    (q : NativeSpacesCone K) (hq : IsColimitDiagram q) {p : E ⟶ K}
    (f : NativeColimitClassifierComparison q p)
    (hf : covariantHEquivalences ((SSet.uliftFunctor.{u + 1, u}).obj K) f) :
    toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map
      (nativeClassifiedColimitTotalToApex q hq f hf)) ≫
      toKanHomotopyCategory.map (liftedColimitApexToConeFiber q ≫ pullback.fst
        (pullback.snd pointedSpacesProjection q) (simplicialRightConePoint.app _)) =
    toKanHomotopyCategory.map (f.left ≫
      (pullbackLeftPullbackSndIso pointedSpacesProjection q (simplicialRightConeDiagram.app _)).inv ≫
      pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app _)) := by
  rw [nativeClassifiedColimitTotalToApex_lift q hq f hf,
    ← pointedColimitApexTotalIso_hom_comp q hq,
    ← Category.assoc, ← classifiedColimitApexTotalIso_hom_comp q hq f hf,
    Iso.inv_hom_id_assoc]
  simp only [Functor.map_comp]

/-- For a supplied native left fibration over the entire cone, the
comparison is already induced by its two original pullback inclusions. -/
def nativeClassifiedRightConeApexBaseIso (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag
      (Over.mk (uliftRightConeProjection.{u, u + 1} p))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    toKanHomotopyCategory.obj (pullback p (simplicialRightConePoint.app K)) ≅
      toKanHomotopyCategory.obj (pullback p (simplicialRightConeDiagram.app K)) :=
  rightConeApexBaseIso p hp
    (((classifiedLeftFibrationColimitConditions_native_tfae q p hp classified).out 1 3).1 hq)

/-- The native cone comparison identifies the two inclusions into the
original cone total space. -/
theorem nativeClassifiedRightConeApexBaseIso_hom_comp
    (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    (p : E ⟶ simplicialRightCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag
      (Over.mk (uliftRightConeProjection.{u, u + 1} p))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    (nativeClassifiedRightConeApexBaseIso q hq p hp classified).hom ≫
      toKanHomotopyCategory.map (pullback.fst p (simplicialRightConeDiagram.app K)) =
    toKanHomotopyCategory.map (pullback.fst p (simplicialRightConePoint.app K)) :=
  rightConeApexBaseIso_hom_comp _ _ _

/-- HTT Corollary 3.3.4.6 in the working universe. A classifying zigzag over
the lift of the original index identifies the original total space with the
actual colimit space, for arbitrary indexing simplicial sets. -/
theorem nonempty_nativeClassifiedColimitTotalIso (q : NativeSpacesCone K) (hq : IsColimitDiagram q)
    (p : E ⟶ K) (classified : LeftFibrationCovariantZigzag (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map p))
      (Over.mk (pointedColimitDiagramProjection q))) :
    Nonempty (toKanHomotopyCategory.obj E ≅ toKanHomotopyCategory.obj (nativeColimitApex q)) := by
  obtain ⟨e⟩ := nonempty_classifiedColimitApexTotalIso q hq _ classified
  obtain ⟨m, hm⟩ := @exists_nativeKanMap E (nativeColimitApex q) (nativeColimitApex_kan q) e.hom
  have : IsIso (toKanHomotopyCategory.map ((SSet.uliftFunctor.{u + 1, u}).map m)) := hm.symm ▸ inferInstanceAs (IsIso e.hom)
  have h : simplicialGeometricWeakEquivalences m :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff m).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 inferInstance)
  let : IsIso (toKanHomotopyCategory.map _) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _ h
  exact ⟨asIso (toKanHomotopyCategory.map m)⟩

end

end HigherToposTheory
