module

public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter2.InfinityColimits
public import HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
public import HigherToposTheory.Chapter4.FilteredPointedRightCones
import HigherToposTheory.Chapter1.HomotopyLeftKanExtension
import HigherToposTheory.Chapter6.SpacesDescent.OriginalArrowModelPushout
import HigherToposTheory.Chapter7.SieveDescentSections
import all HigherToposTheory.Chapter3.RelativeNerveLeftAdjointFiber
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy colimits of Kan complexes are colimits in spaces

Let `F` be a strict diagram of Kan complexes on a small category `C`, and let `c` be a cocone
under `F` whose vertex is a Kan complex. The nerve of `c` is a colimit diagram in `spaces`
exactly when `c` is a homotopy colimit cocone for the Kan–Quillen model structure
(`isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit`). This is
[HTT Theorem 4.2.4.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=275) for the
simplicial category of Kan complexes and an ordinary indexing category.

Here homotopy colimits are those of HTT §A.2.8. The printed theorem uses homotopy colimits which
are tested on mapping spaces (HTT Remark A.3.3.13). For simplicial sets, a cocone is a homotopy
colimit in the sense of §A.2.8 exactly when it passes the mapping-space test against every Kan
complex (HTT Remark A.3.3.14, `isHomotopyColimit_iff_forall_contravariantHom`), and
`isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit_of_recognition` derives the theorem
from the general recognition theorem `homotopyColimitRecognition`. Both are in
`HigherToposTheory.Chapter4.StrictKanColimitRecognition` and the module it imports.

Both conditions say that the relative nerve of `F` maps to the vertex of `c` by a weak
equivalence. For the colimit in `spaces` this is
`isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap`. For the homotopy colimit, the
free diagram on the relative nerve of `F` is a projectively cofibrant replacement of `F`, and its
ordinary colimit is the relative nerve itself (`RelativeNerve.leftAdjointIsColimit`).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C]

namespace RelativeNerve

/-- The cocone under the free diagram on `X` which forgets the arrow out of the last vertex. -/
@[expose]
def leftAdjointCocone (X : Over (nerve C)) : Cocone (leftAdjointFunctor.obj X) where
  pt := X.left
  ι :=
    { app := leftAdjointValueToInput X
      naturality _ _ _ := by rfl }

/-- The simplex of the free diagram at its own last vertex. -/
private def lastSimplex (X : Over (nerve C)) (d : SimplexCategoryᵒᵖ) (x : X.left.obj d) :
    LeftAdjointSimplex X ((X.hom.app d x).obj (Fin.last d.unop.len)) d :=
  ⟨x, X.hom.app d x, rfl, 𝟙 _⟩

private theorem cocone_app_eq {X : Over (nerve C)} (s : Cocone (leftAdjointFunctor.obj X))
    {c : C} {d : SimplexCategoryᵒᵖ} (y : LeftAdjointSimplex X c d) :
    (s.ι.app c).app d y = (s.ι.app _).app d (lastSimplex X d y.simplex) := by
  obtain ⟨x, b, hb, f⟩ := y
  subst hb
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (s.ι.naturality f) d)
    (lastSimplex X d x)
  have hf : ((leftAdjointFunctor.obj X).map f).app d (lastSimplex X d x) =
      (⟨x, X.hom.app d x, rfl, f⟩ : LeftAdjointSimplex X c d) :=
    congrArg (fun g ↦ (⟨x, X.hom.app d x, rfl, g⟩ : LeftAdjointSimplex X c d))
      (Category.id_comp f)
  exact (congrArg ((s.ι.app c).app d) hf).symm.trans h

/-- The free diagram on a simplicial set `X` over the nerve of `C` has colimit `X`. -/
def leftAdjointIsColimit (X : Over (nerve C)) : IsColimit (leftAdjointCocone X) where
  desc s :=
    { app d := ↾fun x ↦ (s.ι.app _).app d (lastSimplex X d x)
      naturality {d e} a := by
        apply ConcreteCategory.hom_ext
        intro x
        have h := (s.ι.app _).naturality_apply a (lastSimplex X d x)
        exact (cocone_app_eq s ((lastSimplex X d x).restrict a)).symm.trans h }
  fac s c := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro y
    exact (cocone_app_eq s y).symm
  uniq s m hm := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm _) d) (lastSimplex X d x)

/-- The free diagram on the relative nerve of a diagram of Kan complexes is a projectively
cofibrant replacement of the diagram. -/
def cofibrantReplacement (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    ProjectiveCofibrantReplacement F where
  diagram := leftAdjointFunctor.obj (relativeNerveFunctor.obj F)
  hom := (adjunction (C := C)).counit.app F
  weakEquivalence := (diagramWeakEquivalences_iff _).2 fun a ↦
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_counit_app F hF a)
  cofibrant := by
    let := projectiveKanQuillenModelCategory C
    exact (isProjectivelyCofibrant_iff_isCofibrant
      (projectiveKanQuillenModelCategory_cofibrations C) _).2 (isCofibrant_leftAdjointFunctor_obj _)

/-- Read on the colimit of the free diagram, a cocone gives the map from the relative nerve. -/
theorem leftAdjointIsColimit_desc_counit {F : C ⥤ SSet.{u}} (c : Cocone F) :
    (leftAdjointIsColimit (relativeNerveFunctor.obj F)).desc
        ((Cocone.precompose ((adjunction (C := C)).counit.app F)).obj c) =
      relativeNerveCoconeMap c.ι := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  change (c.ι.app _).app d (counitValue (⟨x, x.base, rfl, 𝟙 _⟩ :
    LeftAdjointSimplex (relativeNerveFunctor.obj F) _ (op d.unop))) = _
  erw [counitValue_mk, F.map_id, relativeNerveCoconeMap_app, yonedaEquiv_comp]

end RelativeNerve

private theorem boundary_rlp :
    SSet.modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]

variable {F : C ⥤ SSet.{u}}

/-- For the Kan–Quillen model structure, the colimit of a single projectively cofibrant
replacement decides whether a cocone is a homotopy colimit. -/
theorem isHomotopyColimit_kanQuillen_iff (c : Cocone F) (R : ProjectiveCofibrantReplacement F)
    {t : Cocone R.diagram} (ht : IsColimit t) :
    IsHomotopyColimit c ↔
      simplicialGeometricWeakEquivalences (ht.desc ((Cocone.precompose R.hom).obj c)) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    MorphismProperty.isSmall_ofHoms _
  let e := ht.coconePointUniqueUpToIso (colimit.isColimit R.diagram)
  have h : e.hom ≫ R.comparison c = ht.desc ((Cocone.precompose R.hom).obj c) := by
    apply ht.hom_ext
    intro a
    rw [ht.fac, ← Category.assoc, ht.comp_coconePointUniqueUpToIso_hom]
    exact colimit.ι_desc _ _
  rw [← h, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  exact (isHomotopyColimit_iff_of_projectiveReplacement boundary_rlp
    SSet.modelCategoryQuillen.fibrations_eq.symm c R).trans (weakEquivalence_iff _)

/-- **The relative nerve computes homotopy colimits.** A cocone under a diagram of Kan complexes
is a homotopy colimit exactly when the relative nerve of the diagram maps to its vertex by a
weak equivalence. The vertex need not be a Kan complex. -/
theorem isHomotopyColimit_iff_relativeNerveCoconeMap (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) :
    IsHomotopyColimit c ↔ simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι) := by
  refine (isHomotopyColimit_kanQuillen_iff c (RelativeNerve.cofibrantReplacement F hF)
    (RelativeNerve.leftAdjointIsColimit (relativeNerveFunctor.obj F))).trans ?_
  exact iff_of_eq (congrArg _ (RelativeNerve.leftAdjointIsColimit_desc_counit c))

/-! ### Opposite values -/

/-- Reversing the values of a diagram preserves projective cofibrancy. -/
private theorem isProjectivelyCofibrant_opFunctor {G : C ⥤ SSet.{u}}
    (hG : IsProjectivelyCofibrant G) : IsProjectivelyCofibrant (G ⋙ opFunctor) := by
  let E := opEquivalence.{u}.congrRight (E := C)
  let i := (Functor.isInitialConst C (initialIsInitial (C := SSet.{u}))).to G
  let j := (Functor.isInitialConst C (initialIsInitial (C := SSet.{u}))).to (G ⋙ opFunctor)
  apply (projectiveCofibrations_iff _).2
  intro X Y p hp hw
  have hi : HasLiftingProperty (E.functor.map i) p := by
    apply (E.toAdjunction.hasLiftingProperty_iff i p).2
    refine (projectiveCofibrations_iff _).1 hG _ ?_ ?_
    · refine (projectiveFibrations_iff _).2 fun a ↦ (HomotopicalAlgebra.fibration_iff _).2 ?_
      exact fibrations_opFunctor_map
        ((HomotopicalAlgebra.fibration_iff _).1 ((projectiveFibrations_iff p).1 hp a))
    · refine (diagramWeakEquivalences_iff _).2 fun a ↦ (weakEquivalence_iff _).2 ?_
      exact (simplicialGeometricWeakEquivalences_opFunctor_map_iff (p.app a)).2
        ((weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff p).1 hw a))
  let e := (((Functor.isInitialConst C (initialIsInitial (C := SSet.{u}))).isInitialObj
    E.functor)).uniqueUpToIso (Functor.isInitialConst C (initialIsInitial (C := SSet.{u})))
  exact (HasLiftingProperty.iff_of_arrow_iso_left (Arrow.isoMk e (Iso.refl _)
    (((Functor.isInitialConst C (initialIsInitial (C := SSet.{u}))).isInitialObj
      E.functor).hom_ext _ _) : Arrow.mk (E.functor.map i) ≅ Arrow.mk j) p).1 hi

/-- Reversing the values of a cocone of simplicial sets preserves and reflects homotopy
colimits. -/
theorem isHomotopyColimit_opFunctor_mapCocone_iff (c : Cocone F) :
    IsHomotopyColimit (opFunctor.mapCocone c) ↔ IsHomotopyColimit c := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : MorphismProperty.IsSmall.{u} SSet.modelCategoryQuillen.I.{u} :=
    MorphismProperty.isSmall_ofHoms _
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement boundary_rlp
    SSet.modelCategoryQuillen.fibrations_eq.symm F
  let R' : ProjectiveCofibrantReplacement (F ⋙ opFunctor) :=
    { diagram := R.diagram ⋙ opFunctor
      hom := Functor.whiskerRight R.hom opFunctor
      weakEquivalence := (diagramWeakEquivalences_iff _).2 fun a ↦ (weakEquivalence_iff _).2
        ((simplicialGeometricWeakEquivalences_opFunctor_map_iff (R.hom.app a)).2
          ((weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff R.hom).1 R.weakEquivalence a)))
      cofibrant := isProjectivelyCofibrant_opFunctor R.cofibrant }
  let : PreservesColimits opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  let ht := colimit.isColimit R.diagram
  let ht' : IsColimit (opFunctor.mapCocone (colimit.cocone R.diagram)) :=
    isColimitOfPreserves opFunctor ht
  have h : ht'.desc ((Cocone.precompose R'.hom).obj (opFunctor.mapCocone c)) =
      opFunctor.map (ht.desc ((Cocone.precompose R.hom).obj c)) := by
    apply ht'.hom_ext
    intro a
    rw [ht'.fac]
    exact ((opFunctor.map_comp _ _).symm.trans ((congrArg opFunctor.map
      (ht.fac ((Cocone.precompose R.hom).obj c) a)).trans (opFunctor.map_comp _ _))).symm
  rw [isHomotopyColimit_kanQuillen_iff _ R' ht', isHomotopyColimit_kanQuillen_iff c R ht, h,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]

/-! ### Colimits in spaces -/

/-- **Homotopy colimits of Kan complexes are colimits in spaces.** Let `c` be a cocone under a
strict diagram of Kan complexes, with a Kan complex as its vertex. Its nerve is a colimit
diagram in `spaces` exactly when `c` is a homotopy colimit for the Kan–Quillen model
structure. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔ IsHomotopyColimit c := by
  rw [← isHomotopyColimit_opFunctor_mapCocone_iff,
    isHomotopyColimit_iff_relativeNerveCoconeMap _ fun a ↦
      let := hF a
      inferInstanceAs (F.obj a).op.KanComplex]
  exact isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap c hF hc

/-- The nerve of a strict cocone of Kan complexes is a colimit diagram in `spaces` exactly when
the relative nerve of the diagram maps to the vertex by a weak equivalence. This removes the
opposite values from `isColimitDiagram_strictKanCoconeNerve_iff_relativeNerveCoconeMap`. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_relativeNerve (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔
      simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι) :=
  (isColimitDiagram_strictKanCoconeNerve_iff_isHomotopyColimit c hF hc).trans
    (isHomotopyColimit_iff_relativeNerveCoconeMap c hF)

end

end HigherToposTheory
