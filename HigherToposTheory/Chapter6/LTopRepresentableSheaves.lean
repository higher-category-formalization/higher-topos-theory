module

public import HigherToposTheory.Chapter6.LTopUniversalSheafMorphisms
public import HigherToposTheory.Chapter6.RepresentableToposSheaves
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter6.CartesianClassifierUniqueness
import HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopCoherentNerve
import HigherToposTheory.Chapter6.LTopLimitReflection
import HigherToposTheory.Chapter6.LTopPushouts
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter7.ToposShape.RTopUniversalFibration
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter6.SpacesUniverseEmbedding

/-!
# Representable sheaves on `LTopᵒᵖ`

This file proves [HTT Example 6.3.5.20](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=646)
(April 9, 2017, printed p. 628) on the ∞-category `LTop` of HTT Definition 6.3.1.5 and the sheaves
`IsLTopSheaf` of HTT Notation 6.3.5.19.

Let `X` be an ∞-topos. The functor `e_X : LTop ⟶ Ŝ` corepresented by `X` is a sheaf, and a sheaf
is called *representable* if it is equivalent to `e_X` for some `X`.

The functor `Map_LTop(X, -)` of `RepresentableToposSheaves.corepresentableFunctor` has values in
`spaces.{u + 2}`, because `LTop.{u}` lies in `SSet.{u + 2}`. The printed functor has values in
`Ŝ = spaces.{u + 1}`. This is possible because `LTop.{u}` is locally `(u + 1)`-small.

* `isLocallySmallQuasicategory_LTop`: the mapping spaces of `LTop.{u}` are essentially
  `(u + 1)`-small.
* `IsCorepresentedBy F x`: the functor `F : LTop ⟶ spaces.{u + 1}` is corepresented by `x`. This
  says that enlarging the values of `F` gives `Map_LTop(x, -)` up to homotopy.
* `exists_isCorepresentedBy` and `IsCorepresentedBy.areHomotopic`: the functor corepresented by `x`
  exists and is unique up to homotopy. By `IsCorepresentedBy.iff_areHomotopic`, a functor is
  corepresented by `x` if and only if it is equivalent to that functor.
* `preservesSmallLimits_etaleSliceFunctor`: the functor `Xᵒᵖ ⟶ LTop`, `V ↦ X_{/V}`, preserves
  small limits. This is HTT Proposition 6.3.5.14 for the functor to `LTop`.
* `IsCorepresentedBy.isLTopSheaf`: **HTT Example 6.3.5.20**, a corepresented functor is a sheaf.
* `IsRepresentableLTopSheaf`: the representable sheaves.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.RepresentableToposSheaves (corepresentableFunctor)
open scoped Simplicial

universe u

namespace HigherToposTheory.LTopRepresentableSheaves

noncomputable section

/-! ### `LTop` is locally small -/

/-- The mapping spaces of `LTop.{u}` are essentially `(u + 1)`-small: the space of maps from `X`
to `Z` is the core of the ∞-category of inverse image functors `X ⟶ Z`. -/
theorem isLocallySmallQuasicategory_LTop :
    IsLocallySmallQuasicategory.{u + 1, u + 2} (LTop.{u} : SSet.{u + 2}) := by
  have : (simplicialNerveFunctor.obj lTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory LTopStrict.{u} _ _ kanComplex_lTopSimplicial_hom
  refine IsLocallySmallQuasicategory.of_categoricalEquivalences (e := lTopNerveIso.{u}.hom)
    (categoricalEquivalences.of_isIso _) fun x y ↦ ?_
  let X := coherentNerveVertexEquiv lTopSimplicial.{u} x
  let Z := coherentNerveVertexEquiv lTopSimplicial.{u} y
  have : (X ⟶[SSet.{u + 2}] Z).KanComplex := kanComplex_lTopSimplicial_hom X Z
  have := Z.val.2
  have := kanComplex_inverseImageCore X.val.1 Z.val.1
  refine ⟨(SSet.uliftFunctor.{u + 2, u + 1}).obj (inverseImageCore X.val.1 Z.val.1),
    fun _ ↦ Small.mk' Equiv.ulift, inferInstance,
    (lTopHomIso X Z).inv ≫ homToRightMappingSpace x y, ?_⟩
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_homToRightMappingSpace x y))

/-! ### Corepresented functors with values in `spaces.{u + 1}` -/

/-- **HTT Example 6.3.5.20.** The functor `F : LTop ⟶ Ŝ` is corepresented by the object `x` of
`LTop`: after the values of `F` are enlarged from `spaces.{u + 1}` to `spaces.{u + 2}`, the functor
`F` is homotopic to `Map_LTop(x, -)`. -/
@[expose] def IsCorepresentedBy (F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1})
    (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) : Prop :=
  AreHomotopic ((SSet.uliftFunctor.{u + 3, u + 2}).map F ≫ spacesValueUniverseLift.{u + 1})
    (corepresentableFunctor (LTop.{u} : SSet.{u + 2}) x)

private theorem presheavesValueLift_evalAtVertex (D : SSet.{u + 1})
    (a : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.op) _⦋0⦌) :
    presheavesValueLift D ≫ evalAtVertex a spaces.{u + 1} =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (evalAtVertex a.down spaces.{u}) ≫
        spacesValueUniverseLift.{u} := by
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  have h₁ : (ihom (U.obj D.op)).map spacesValueUniverseLift.{u} ≫ evalAtVertex a spaces.{u + 1} =
      evalAtVertex a (U.obj spaces.{u}) ≫ spacesValueUniverseLift.{u} := by
    rw [← Category.id_comp ((ihom (U.obj D.op)).map spacesValueUniverseLift.{u}),
      comp_evalAtVertex, uncurry_natural_right, ← Category.assoc, ← comp_evalAtVertex,
      Category.id_comp]
  have h₂ : simplicialULiftExpComparison.{u + 1, u + 2} D.op spaces.{u} ≫
      evalAtVertex a (U.obj spaces.{u}) = U.map (evalAtVertex a.down spaces.{u}) := by
    rw [comp_evalAtVertex, ← Category.id_comp (evalAtVertex a.down spaces.{u}), comp_evalAtVertex,
      uncurry_id_eq_ev, simplicialULiftExpComparison, uncurry_curry, Functor.map_comp,
      ← Category.assoc]
    congr 1
    have h : lift (SSet.const a) (𝟙 (U.obj ((ihom D.op).obj spaces.{u}))) =
        U.map (lift (SSet.const a.down) (𝟙 ((ihom D.op).obj spaces.{u}))) ≫
          Functor.OplaxMonoidal.δ U D.op ((ihom D.op).obj spaces.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [h, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  rw [presheavesValueLift, Category.assoc, h₁, ← Category.assoc, h₂]

/-- Every object of `LTop` corepresents a functor `LTop ⟶ Ŝ`. -/
theorem exists_isCorepresentedBy (x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}, IsCorepresentedBy F x := by
  let j := locallySmallYonedaEmbedding (LTop.{u} : SSet.{u + 2}) isLocallySmallQuasicategory_LTop
  have hj := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding (LTop.{u} : SSet.{u + 2})
    isLocallySmallQuasicategory_LTop
  refine ⟨j ≫ evalAtVertex (opObjEquiv.symm x) spaces.{u + 1}, ?_⟩
  have h := hj.comp_right (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 2})
  rw [Category.assoc, presheavesValueLift_evalAtVertex, ← Category.assoc, ← Functor.map_comp] at h
  exact h

/-- The functor corepresented by an object of `LTop` is unique up to homotopy. -/
theorem IsCorepresentedBy.areHomotopic {F G : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    {x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (hF : IsCorepresentedBy F x)
    (hG : IsCorepresentedBy G x) : AreHomotopic F G :=
  have : ((SSet.uliftFunctor.{u + 3, u + 2}).obj spaces.{u + 1}).Quasicategory :=
    (quasicategory_ulift_iff spaces.{u + 1}).2 inferInstance
  areHomotopic_of_uliftFunctor_map (ColimitCompletion.areHomotopic_of_comp_isFullyFaithful
    spacesValueUniverseLift_isFullyFaithful (hF.trans hG.symm))

/-- A functor homotopic to a functor corepresented by `x` is corepresented by `x`. -/
theorem IsCorepresentedBy.of_areHomotopic {F G : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    {x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (hF : IsCorepresentedBy F x) (h : AreHomotopic F G) :
    IsCorepresentedBy G x :=
  (((ToposShape.areHomotopic_uliftFunctor_map.{u + 2, u + 3} h).comp_right
    spacesValueUniverseLift.{u + 1}).symm).trans hF

/-- Let `E` be the functor corepresented by `x`. A functor is corepresented by `x` if and only if it
is equivalent to `E`. -/
theorem IsCorepresentedBy.iff_areHomotopic {E F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    {x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (hE : IsCorepresentedBy E x) :
    IsCorepresentedBy F x ↔ AreHomotopic F E :=
  ⟨fun hF ↦ hF.areHomotopic hE, fun h ↦ hE.of_areHomotopic h.symm⟩

/-- The value at `x` of a functor corepresented by `x` is not empty: it contains the identity. -/
theorem IsCorepresentedBy.nonempty_app_self {F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    {x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (hF : IsCorepresentedBy F x) :
    Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) x)).obj _⦋0⦌) := by
  obtain ⟨v⟩ := (RepresentableToposSheaves.nonempty_app_iff_of_areHomotopic hF (ULift.up x)).2
    (RepresentableToposSheaves.nonempty_corepresentableFunctor_self _ x)
  have h := spacesValueUniverseLift_vertex.{u + 1} (ULift.up (F.app (op ⦋0⦌) x))
  change (spaces.vertexEquiv (spacesValueUniverseLift.{u + 1}.app (op ⦋0⦌)
    (ULift.up (F.app (op ⦋0⦌) x)))).obj _⦋0⦌ at v
  rw [h, spaces.vertexEquiv_ofKan] at v
  unfold liftKanObj at v
  split at v
  · rename_i hpt
    rw [show spaces.vertexEquiv (F.app (op ⦋0⦌) x) = onePointSpace.{u + 1} from hpt]
    exact ⟨PUnit.unit⟩
  · exact ⟨ULift.down v⟩

/-! ### The slices of an ∞-topos, as a functor to `LTop` -/

/-- **HTT Proposition 6.3.5.14**, for the functor to `LTop`. Let `X` be an ∞-topos. The functor
`Xᵒᵖ ⟶ LTop` that sends `V` to the slice `X_{/V}` preserves small limits. -/
theorem preservesSmallLimits_etaleSliceFunctor {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    UniversalToposSheafMorphisms.PreservesSmallLimits.{u} (etaleSliceFunctor hX) := by
  have := hX.quasicategory_ambient
  let A := (SSet.uliftFunctor.{u + 2, u + 1}).obj X
  let g : A.op ⟶ catInfinity.{u + 1} := etaleSliceFunctor hX ≫ LTop.{u}.ι
  have hc : ClassifiesCartesianFibration (targetEval X) (oppositeOfClassifier g) :=
    (classifiesCartesianFibration_iff (isCartesianFibration_targetEval hX)).2
      (classifies_etaleSliceFunctor hX)
  have hpres : PresheafAmbient.PreservesSmallColimits.{u, u + 2} (oppositeOfClassifier g) :=
    hc.preservesSmallColimits_of_descent.{u, u + 1} hX.admitsSmallColimits
      fun _ _ _ h₁ h₂ ↦ hX.isColimitDiagram_iff_isCartesianTransformation h₁ h₂
  let c : A ⟶ catInfinity.{u + 1}.op := opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map g
  have hc' : PresheafAmbient.PreservesSmallColimits.{u, u + 2} c := by
    intro K _ q hq
    have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
    have : A.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
    have h : IsColimitDiagram (q ≫ c ≫ catInfinity.oppositeIso.{u + 1}.hom) := hpres q hq
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso catInfinity.oppositeIso.{u + 1}.hom) (q ≫ c)).1
      ((congrArg IsColimitDiagram (Category.assoc q c _)).mpr h)
  have hlim : RepresentableToposSheaves.PreservesSmallLimits.{u}
      (RepresentableToposSheaves.oppositeFunctor c) :=
    (RepresentableToposSheaves.preservesSmallLimits_oppositeFunctor_iff c).2 hc'
  have hg : RepresentableToposSheaves.oppositeFunctor c = g := by
    have hnat : opFunctor.map (opFunctor.map g) ≫
        (opFunctorCompOpFunctorIso.app catInfinity.{u + 1}).hom =
        (opFunctorCompOpFunctorIso.app A.op).hom ≫ g :=
      opFunctorCompOpFunctorIso.hom.naturality g
    have hid : opFunctor.map (opFunctorCompOpFunctorIso.inv.app A) ≫
        (opFunctorCompOpFunctorIso.app A.op).hom = 𝟙 A.op := by
      rfl
    unfold RepresentableToposSheaves.oppositeFunctor
    rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc, hid, Category.id_comp]
  intro K _ q hq
  apply isLimitDiagram_LTop_of_isLimitDiagram_catInfinity
  have h : IsLimitDiagram (q ≫ g) := hg ▸ hlim q hq
  exact (congrArg IsLimitDiagram (Category.assoc q _ _)).mpr h

/-! ### HTT Example 6.3.5.20 -/

/-- **HTT Example 6.3.5.20.** Let `X` be an ∞-topos. The functor `e_X : LTop ⟶ Ŝ` corepresented by
`X` is a sheaf on `LTopᵒᵖ`: for every ∞-topos `Y`, the composite of `e_X` with the functor
`Yᵒᵖ ⟶ LTop`, `V ↦ Y_{/V}`, preserves small limits. -/
theorem IsCorepresentedBy.isLTopSheaf {F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    {x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (hF : IsCorepresentedBy F x) : IsLTopSheaf.{u} F := by
  intro i K _ q hq
  change IsLimitDiagram (q ≫ etaleSliceFunctor i.isTopos ≫ F)
  have h₁ : IsLimitDiagram (q ≫ etaleSliceFunctor i.isTopos) :=
    preservesSmallLimits_etaleSliceFunctor i.isTopos q hq
  have h₂ := RepresentableToposSheaves.isLimitDiagram_corepresentableFunctor x _
    ((isLimitDiagram_liftLeftCone_iff _).2 h₁)
  have h₃ := (isLimitDiagram_iff_of_areHomotopic
    (hF.comp_left (liftLeftCone (q ≫ etaleSliceFunctor i.isTopos)))).2 h₂
  have h₄ : liftLeftCone (q ≫ etaleSliceFunctor i.isTopos) ≫
      (SSet.uliftFunctor.{u + 3, u + 2}).map F ≫ spacesValueUniverseLift.{u + 1} =
      liftLeftCone ((q ≫ etaleSliceFunctor i.isTopos) ≫ F) ≫ spacesValueUniverseLift.{u + 1} := by
    simp [liftLeftCone, Category.assoc]
  rw [h₄] at h₃
  exact (congrArg IsLimitDiagram (Category.assoc q _ _)).mp
    ((isLimitDiagram_spacesValueUniverseLift_iff _).1 h₃)

/-- **HTT Example 6.3.5.20.** A functor `F : LTop ⟶ Ŝ` is a *representable sheaf* if it is
corepresented by an object of `LTop`, that is, by an ∞-topos. -/
@[expose] def IsRepresentableLTopSheaf (F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}) : Prop :=
  ∃ x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌, IsCorepresentedBy F x

/-- A representable sheaf is a sheaf. -/
theorem IsRepresentableLTopSheaf.isLTopSheaf {F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}}
    (hF : IsRepresentableLTopSheaf F) : IsLTopSheaf.{u} F :=
  hF.choose_spec.isLTopSheaf

/-- A representable sheaf is an object of `Shv̂(LTopᵒᵖ)`. -/
theorem IsRepresentableLTopSheaf.mem_lTopSheaves
    {F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}} (hF : IsRepresentableLTopSheaf F) :
    functionSpaceVertexEquiv (LTop.{u} : SSet.{u + 2}) spaces.{u + 1} F ∈
      lTopSheaves.{u}.obj (op ⦋0⦌) := by
  rw [mem_lTopSheaves_obj_zero, Equiv.symm_apply_apply]
  exact hF.isLTopSheaf

/-- Being a representable sheaf is invariant under equivalence of functors. -/
theorem isRepresentableLTopSheaf_iff_of_areHomotopic
    {F G : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1}} (h : AreHomotopic F G) :
    IsRepresentableLTopSheaf F ↔ IsRepresentableLTopSheaf G :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.of_areHomotopic h⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.of_areHomotopic h.symm⟩⟩

/-- **HTT Example 6.3.5.20.** Every ∞-topos `X` corepresents a sheaf `e_X` on `LTopᵒᵖ`. -/
theorem exists_isCorepresentedBy_of_isInfinityTopos {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) :
    ∃ F : (LTop.{u} : SSet.{u + 2}) ⟶ spaces.{u + 1},
      IsCorepresentedBy F (lTopVertexOf hX) ∧ IsLTopSheaf.{u} F := by
  obtain ⟨F, hF⟩ := exists_isCorepresentedBy (lTopVertexOf hX)
  exact ⟨F, hF, hF.isLTopSheaf⟩

end

end HigherToposTheory.LTopRepresentableSheaves
