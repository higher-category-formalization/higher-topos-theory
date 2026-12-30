module

public import HigherToposTheory.Chapter4.OrdinaryNerveCocones
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter4.CoproductColimits
public import HigherToposTheory.Chapter4.FiniteProductDiagrams
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter4.OrdinaryNerveCocones
import all HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids
import LeanFormalizations.Quasicategories.NerveJoin
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Ordinary cones and limits in the simplicial nerve

This is the limit counterpart of `HigherToposTheory.Chapter4.OrdinaryNerveCocones`, extending
the mounted `nerveConeDiagram` and `isLimitDiagram_nerveConeDiagram_iff` from
`HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids` for the ordinary-category comparison on
the limit side of
[HTT Definition 1.2.13.4 and Remark 1.2.13.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=65)
(April 2017, printed pp. 46–47).

* `nerveConeDiagram c : Δ⁰ ⋆ N(I) ⟶ N(C)` and `isLimitDiagram_nerveConeDiagram_iff` are imported
  from `HigherToposTheory.Chapter6.OrdinaryEfficientGroupoids`. The lemmas `nerveConeDiagram_inr`,
  `nerveConeDiagram_inl` and `nerveConeDiagram_leg` identify its restriction to `N(I)` with
  `nerveMap F`, its cone point with `c.pt`, and its edge from the cone point to `i` with the leg
  `c.π.app i`. The edge is `ordinaryNerveConeLeg i`; `ordinaryNerveConeLeg_source` and
  `ordinaryNerveConeLeg_target` give its endpoints.
* `leftCone_nerve_hom_ext`: a map `Δ⁰ ⋆ N(I) ⟶ N(C)` is fixed by its cone point, its restriction
  to `N(I)` and its legs. Hence `eq_nerveConeDiagram`: a map with the cone point, restriction and
  legs of `c` is `nerveConeDiagram c`.
* `opFunctor_map_nerveConeDiagram` and `oppositeLimitConeDiagram_nerveConeDiagram`: via
  `leftCone_nerve_hom_ext`, the simplicial opposite of `nerveConeDiagram c` agrees with the
  right-cone diagram of `c.op` read through `nerveOpIso` and `simplicialLeftConeOpIso`.
* Specializations: shapes equivalent to a small category
  (`isLimitDiagram_nerveConeDiagram_whisker_iff`), products of families
  (`isProductDiagram_nerveConeDiagram_iff`), binary products
  (`isProductDiagram_nerveConeDiagram_binaryFan_iff`), pullbacks over `AsSmall WalkingCospan`,
  the cospan shape of `SimplicialObjectRestriction.FaceCospan`
  (`isLimitDiagram_nerveConeDiagram_pullbackCone_iff`), and terminal objects as empty products
  (`isProductDiagram_emptyProductCone_nerve_iff`, from `isFinal_nerve_iff_nonempty_isTerminal`).

The categories `I` and `C` are small in the same universe, as in the cocone file; the terminal
object statement holds for any category. The bodies of `ordinaryNerveCoconeLeg` and
`nerveConeDiagram_eq_join` are read through `import all` of `OrdinaryNerveCocones` and
`OrdinaryEfficientGroupoids`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- `simplicialLeftConeOpIso`, typed with the Book's joins. -/
private def leftConeOpIso (K : SSet.{u}) :
    (simplicialJoin (Δ[0] : SSet.{u}) K).op ≅ simplicialJoin K.op (Δ[0] : SSet.{u}) :=
  simplicialLeftConeOpIso K

private theorem opFunctor_map_inr_leftConeOpIso (K : SSet.{u}) :
    opFunctor.map (simplicialJoinInr (Δ[0] : SSet.{u}) K) ≫ (leftConeOpIso K).hom =
      simplicialJoinInl K.op Δ[0] :=
  ((Iso.comp_inv_eq _).1 (simplicialLeftConeOpIso_inv_diagram K)).symm

private theorem opFunctor_map_inl_leftConeOpIso (K : SSet.{u}) :
    opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫ (leftConeOpIso K).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ simplicialJoinInr K.op Δ[0] :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 K.op ×ₘ (stdSimplex.opIso ⦋0⦌).hom))
      (LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) K)).trans
      (LeanFormalizations.Quasicategories.simplicialJoinInr_naturality (𝟙 K.op)
        (stdSimplex.opIso ⦋0⦌).hom))

variable {I C : Type u} [SmallCategory I] [SmallCategory C]

/-- Opposite-cocone construction of the left-cone diagram `Δ⁰ ⋆ N(I) ⟶ N(C)`, shown below
to agree with `nerveConeDiagram` from `Chapter6.OrdinaryEfficientGroupoids`. -/
private def opNerveConeDiagram {F : I ⥤ C} (c : Cone F) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C :=
  SSet.opEquivalence.fullyFaithfulFunctor.preimage
    ((leftConeOpIso (nerve I)).hom ≫
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom)

private theorem opFunctor_map_opNerveConeDiagram {F : I ⥤ C} (c : Cone F) :
    opFunctor.map (opNerveConeDiagram c) = (simplicialLeftConeOpIso (nerve I)).hom ≫
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _

private theorem opFunctor_map_opNerveConeDiagram' {F : I ⥤ C} (c : Cone F) :
    opFunctor.map (opNerveConeDiagram c) = (leftConeOpIso (nerve I)).hom ≫
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom :=
  SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _

private theorem oppositeLimitConeDiagram_opNerveConeDiagram {F : I ⥤ C} (c : Cone F) :
    oppositeLimitConeDiagram (opNerveConeDiagram c) =
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom :=
  (congrArg ((leftConeOpIso (nerve I)).inv ≫ ·) (opFunctor_map_opNerveConeDiagram' c)).trans
    (Iso.inv_hom_id_assoc _ _)

private theorem opNerveConeDiagram_inr {F : I ⥤ C} (c : Cone F) :
    simplicialJoinInr _ _ ≫ opNerveConeDiagram c = nerveMap F := by
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change opFunctor.map (simplicialJoinInr _ _ ≫ opNerveConeDiagram c) = opFunctor.map (nerveMap F)
  rw [Functor.map_comp, opFunctor_map_opNerveConeDiagram',
    reassoc_of% opFunctor_map_inr_leftConeOpIso, reassoc_of% simplicialJoinInl_naturality,
    nerveCoconeDiagram_inl_assoc, nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

private theorem opNerveConeDiagram_inl {F : I ⥤ C} (c : Cone F) :
    simplicialJoinInl _ _ ≫ opNerveConeDiagram c =
      SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) := by
  apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
  change opFunctor.map (simplicialJoinInl _ _ ≫ opNerveConeDiagram c) =
    opFunctor.map (SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt))
  rw [Functor.map_comp, opFunctor_map_opNerveConeDiagram',
    reassoc_of% opFunctor_map_inl_leftConeOpIso, reassoc_of% simplicialJoinInr_naturality,
    Category.id_comp, nerveCoconeDiagram_inr_assoc]
  rw [← cancel_epi (stdSimplex.opIso ⦋0⦌).inv, Iso.inv_hom_id_assoc]
  apply SSet.yonedaEquiv.injective
  rw [LeanFormalizations.Quasicategories.yonedaEquiv_map_op, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  refine ComposableArrows.ext₀ ?_
  exact nerveOpIso_hom_app_obj C _ 0

/-! ### Legs -/

/-- The one-object category used as the cone point. -/
private abbrev conePoint := ULift.{u} (Fin 1)

private theorem conePoint_nerveJoinIso_inl (A B : Type u) [SmallCategory A] [SmallCategory B] :
    nerveMap (Join.inclLeft A B) ≫ (nerveJoinIso A B).hom = simplicialJoinInl _ _ := by
  have h : simplicialJoinInl _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclLeft A B) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl A B
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem conePoint_nerveJoinIso_inr (A B : Type u) [SmallCategory A] [SmallCategory B] :
    nerveMap (Join.inclRight A B) ≫ (nerveJoinIso A B).hom = simplicialJoinInr _ _ := by
  have h : simplicialJoinInr _ _ ≫ (nerveJoinIso A B).inv = nerveMap (Join.inclRight A B) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr A B
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The edge in the left cone from the cone point to the vertex named by `i`. -/
def ordinaryNerveConeLeg (i : I) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve I) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) i)) ≫
    (nerveJoinIso (conePoint.{u}) I).hom ≫
    simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve I))

private abbrev vertex0 : ⦋0⦌ ⟶ ⦋1⦌ := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌
private abbrev vertex1 : ⦋0⦌ ⟶ ⦋1⦌ := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌

/-- The vertex of `N(A)` named by `a`, as a map from `Δ⁰`. -/
private abbrev nerveVertexMap {A : Type u} [SmallCategory A] (a : A) :
    (Δ[0] : SSet.{u}) ⟶ nerve A :=
  (SSet.stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap ((Functor.const conePoint.{u}).obj a)

private theorem nerveVertex_eq {A : Type u} [SmallCategory A] (a : A) :
    nerveVertexMap a = SSet.yonedaEquiv.symm (nerveEquiv.symm a) := by
  apply SSet.yonedaEquiv.injective
  refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv.apply_symm_apply _).symm)
  exact ComposableArrows.ext₀ rfl

/-- The source of the leg is the cone point. -/
private theorem stdSimplex_map_comp_ordinaryNerveConeLeg_source (i : I) :
    SSet.stdSimplex.map vertex0 ≫ ordinaryNerveConeLeg i = simplicialJoinInl _ _ := by
  have h1 : SSet.stdSimplex.map vertex0 ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) i)) =
        (SSet.stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap (Join.inclLeft conePoint.{u} I) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_naturality _ _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl
  rw [ordinaryNerveConeLeg, reassoc_of% h1, reassoc_of% conePoint_nerveJoinIso_inl,
    simplicialJoinInl_naturality, Iso.hom_inv_id_assoc]

/-- The target of the leg is the vertex named by `i`. -/
private theorem stdSimplex_map_comp_ordinaryNerveConeLeg_target (i : I) :
    SSet.stdSimplex.map vertex1 ≫ ordinaryNerveConeLeg i =
      nerveVertexMap i ≫ simplicialJoinInr _ _ := by
  have h1 : SSet.stdSimplex.map vertex1 ≫
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) i)) =
        nerveVertexMap i ≫ nerveMap (Join.inclRight conePoint.{u} I) := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_naturality _ _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl
  rw [ordinaryNerveConeLeg, reassoc_of% h1, reassoc_of% conePoint_nerveJoinIso_inr,
    simplicialJoinInr_naturality, Category.id_comp, Category.assoc]

private theorem vertex0_eq_δ : vertex0 = SimplexCategory.δ (1 : Fin 2) := by
  ext x
  fin_cases x
  rfl

private theorem vertex1_eq_δ : vertex1 = SimplexCategory.δ (0 : Fin 2) := by
  ext x
  fin_cases x
  rfl

/-- The leg at `i` starts at the cone point. -/
@[reassoc]
theorem ordinaryNerveConeLeg_source (i : I) :
    stdSimplex.δ (1 : Fin 2) ≫ ordinaryNerveConeLeg i = simplicialJoinInl _ _ := by
  change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ _ = _
  rw [← vertex0_eq_δ]
  exact stdSimplex_map_comp_ordinaryNerveConeLeg_source i

/-- The leg at `i` ends at the vertex of `N(I)` named by `i`. -/
@[reassoc]
theorem ordinaryNerveConeLeg_target (i : I) :
    stdSimplex.δ (0 : Fin 2) ≫ ordinaryNerveConeLeg i =
      SSet.yonedaEquiv.symm (nerveEquiv.symm i) ≫ simplicialJoinInr _ _ := by
  change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ _ = _
  rw [← vertex1_eq_δ, ← nerveVertex_eq]
  exact stdSimplex_map_comp_ordinaryNerveConeLeg_target i

/-- `N(A) ⋆ Δ⁰ ≅ N(A ⋆ [0])`. -/
private def rightConeNerveIso (A : Type u) [SmallCategory A] :
    simplicialJoin (nerve A) (Δ[0] : SSet.{u}) ≅ nerve (Join A conePoint.{u}) :=
  simplicialJoinBifunctor.mapIso ((Iso.refl _).prod (SSet.stdSimplex.isoNerve.{u} 0)) ≪≫
    (nerveJoinIso A conePoint.{u}).symm

private theorem inl_rightConeNerveIso (A : Type u) [SmallCategory A] :
    simplicialJoinInl _ _ ≫ (rightConeNerveIso A).hom =
      nerveMap (Join.inclLeft A conePoint.{u}) := by
  have h : simplicialJoinInl _ _ ≫ (nerveJoinIso A conePoint.{u}).inv =
      nerveMap (Join.inclLeft A conePoint.{u}) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl A conePoint.{u}
  change simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map
    (𝟙 (nerve A) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫ (nerveJoinIso A conePoint.{u}).inv = _
  rw [reassoc_of% simplicialJoinInl_naturality, Category.id_comp, h]

private theorem inr_rightConeNerveIso (A : Type u) [SmallCategory A] :
    simplicialJoinInr _ _ ≫ (rightConeNerveIso A).hom =
      (SSet.stdSimplex.isoNerve.{u} 0).hom ≫ nerveMap (Join.inclRight A conePoint.{u}) := by
  have h : simplicialJoinInr _ _ ≫ (nerveJoinIso A conePoint.{u}).inv =
      nerveMap (Join.inclRight A conePoint.{u}) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inr A conePoint.{u}
  change simplicialJoinInr _ _ ≫ simplicialJoinBifunctor.map
    (𝟙 (nerve A) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫ (nerveJoinIso A conePoint.{u}).inv = _
  rw [reassoc_of% simplicialJoinInr_naturality, h]

-- `ordinaryNerveCoconeLeg` is not exposed; the `change` below unfolds its body from
-- `OrdinaryNerveCocones` through `import all`. Changes to that definition require changes here.
private theorem ordinaryNerveCoconeLeg_rightConeNerveIso {A : Type u} [SmallCategory A] (a : A) :
    ordinaryNerveCoconeLeg a ≫ (rightConeNerveIso A).hom =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge a (ULift.up 0 : conePoint.{u}))) := by
  change (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (Join.edge a (ULift.up 0 : conePoint.{u}))) ≫
    (nerveJoinIso A conePoint.{u}).hom ≫
      simplicialJoinBifunctor.map (𝟙 (nerve A) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).inv)) ≫
    simplicialJoinBifunctor.map (𝟙 (nerve A) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
      (nerveJoinIso A conePoint.{u}).inv = _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Category.id_comp,
    Iso.inv_hom_id, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id,
    Category.comp_id]

private theorem rev_vertex0 : SimplexCategory.rev.map vertex0 = vertex1 := by
  ext i
  fin_cases i
  rfl

private theorem rev_vertex1 : SimplexCategory.rev.map vertex1 = vertex0 := by
  ext i
  fin_cases i
  rfl

/-- Reading the vertex named by `i` in the opposite nerve. -/
private theorem opVertex_nerveOpIso_inv (a : I) :
    (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (nerveVertexMap a) ≫
      (nerveOpIso I).inv = nerveVertexMap (op a) := by
  apply SSet.yonedaEquiv.injective
  refine (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
    ((SSet.yonedaEquiv_comp _ _).trans ?_)
  refine (congrArg ((nerveOpIso I).inv.app (op ⦋0⦌))
    (LeanFormalizations.Quasicategories.yonedaEquiv_map_op _)).trans ?_
  refine (nerveOpIso_inv_app I _).trans ?_
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
  exact ComposableArrows.ext₀ rfl

private theorem stdSimplex_map_comp_opIso_inv (f : ⦋0⦌ ⟶ ⦋1⦌) :
    SSet.stdSimplex.map f ≫ (SSet.stdSimplex.opIso ⦋1⦌).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
        opFunctor.map (SSet.stdSimplex.map (SimplexCategory.rev.map f)) :=
  LeanFormalizations.Quasicategories.stdSimplex_opIso_inv_naturality f

/-- The opposite of the cone leg at `i` is the cocone leg at `op i`. -/
private theorem ordinaryNerveConeLeg_opposite (i : I) :
    (SSet.stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map (ordinaryNerveConeLeg i) ≫
      (leftConeOpIso (nerve I)).hom ≫
        simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) =
      ordinaryNerveCoconeLeg (op i) := by
  rw [← cancel_mono (rightConeNerveIso Iᵒᵖ).hom, ordinaryNerveCoconeLeg_rightConeNerveIso]
  have hu := LeanFormalizations.Quasicategories.uniqueMixedSimplices_nerveJoin Iᵒᵖ conePoint.{u}
    (nerveVertexMap (op i)) (SSet.stdSimplex.isoNerve.{u} 0).hom
  refine hu.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · change SSet.stdSimplex.map vertex0 ≫ _ = _
    simp only [Category.assoc]
    rw [reassoc_of% stdSimplex_map_comp_opIso_inv, rev_vertex0, ← Functor.map_comp_assoc,
      stdSimplex_map_comp_ordinaryNerveConeLeg_target, Functor.map_comp, Category.assoc,
      reassoc_of% opFunctor_map_inr_leftConeOpIso, reassoc_of% simplicialJoinInl_naturality,
      inl_rightConeNerveIso, reassoc_of% opVertex_nerveOpIso_inv]
  · change SSet.stdSimplex.map vertex1 ≫ _ = _
    simp only [Category.assoc]
    rw [reassoc_of% stdSimplex_map_comp_opIso_inv, rev_vertex1, ← Functor.map_comp_assoc,
      stdSimplex_map_comp_ordinaryNerveConeLeg_source,
      reassoc_of% opFunctor_map_inl_leftConeOpIso, reassoc_of% simplicialJoinInr_naturality,
      Category.id_comp, inr_rightConeNerveIso, Iso.inv_hom_id_assoc]
  · apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_naturality _ _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl
  · apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_naturality _ _).symm.trans
      (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl

private theorem opNerveConeDiagram_leg {F : I ⥤ C} (c : Cone F) (i : I) :
    SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ opNerveConeDiagram c) =
      ComposableArrows.mk₁ (c.π.app i) := by
  have h : (SSet.stdSimplex.opIso ⦋1⦌).inv ≫
      opFunctor.map (ordinaryNerveConeLeg i ≫ opNerveConeDiagram c) =
      ordinaryNerveCoconeLeg (op i) ≫ nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom := by
    rw [Functor.map_comp, opFunctor_map_opNerveConeDiagram', ← ordinaryNerveConeLeg_opposite]
    simp only [Category.assoc]
  have h2 : SSet.opObjEquiv.symm
      (SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ opNerveConeDiagram c)) =
      (nerveOpIso C).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ (c.op.ι.app (op i))) := by
    rw [← LeanFormalizations.Quasicategories.yonedaEquiv_map_op, h, ← Category.assoc,
      SSet.yonedaEquiv_comp (ordinaryNerveCoconeLeg (op i) ≫ nerveCoconeDiagram c.op),
      nerveCoconeDiagram_leg]
  have h3 := congrArg SSet.opObjEquiv h2
  rw [Equiv.apply_symm_apply] at h3
  rw [h3]
  refine ComposableArrows.ext₁ ((nerveOpIso_hom_app_obj C _ 0).trans rfl)
    ((nerveOpIso_hom_app_obj C _ 1).trans rfl) ?_
  exact (nerveOpIso_hom_app_map C _ _).trans rfl

/-- The cone diagram restricts to the nerve of the original diagram. -/
-- Unfolds `nerveConeDiagram` through `import all OrdinaryEfficientGroupoids`.
@[reassoc]
theorem nerveConeDiagram_inr {F : I ⥤ C} (c : Cone F) :
    simplicialJoinInr _ _ ≫ nerveConeDiagram c = nerveMap F :=
  (simplicialOvercategoryVertexEquiv (nerveMap F)
    ((nerveConeComparison F).app (op ⦋0⦌) (nerveVertex c))).property

/-- The cone point of the cone diagram is the ordinary cone point. -/
-- Uses `nerveConeDiagram_eq_join` from `OrdinaryEfficientGroupoids` through `import all`.
@[reassoc]
theorem nerveConeDiagram_inl {F : I ⥤ C} (c : Cone F) :
    simplicialJoinInl _ _ ≫ nerveConeDiagram c = SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) := by
  have hInl : simplicialJoinInl (nerve ConePointCat.{u}) (nerve I) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso ConePointCat.{u} I).inv =
        nerveMap (Join.inclLeft ConePointCat.{u} I) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl ConePointCat.{u} I
  have hcomp : nerveMap (Join.inclLeft ConePointCat.{u} I) ≫
      nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) =
        nerveMap ((Functor.const ConePointCat.{u}).obj c.pt) :=
    (nerveFunctor.map_comp (Join.inclLeft ConePointCat.{u} I).toCatHom
      (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)).toCatHom).symm
  calc
    simplicialJoinInl _ _ ≫ nerveConeDiagram c
      = (stdSimplex.isoNerve.{u} 0).hom ≫
          (simplicialJoinInl (nerve ConePointCat.{u}) (nerve I) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso ConePointCat.{u} I).inv) ≫
            nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
        rw [nerveConeDiagram_eq_join, reassoc_of% simplicialJoinInl_naturality]
        rfl
    _ = (stdSimplex.isoNerve.{u} 0).hom ≫
          nerveMap (Join.inclLeft ConePointCat.{u} I) ≫
            nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
        rw [hInl]
    _ = SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt) := by
        rw [hcomp]
        exact nerveVertex_eq c.pt

/-- Evaluation on the cone edge gives the literal ordinary cone leg. -/
-- Uses `nerveConeDiagram_eq_join` from `OrdinaryEfficientGroupoids` through `import all`.
theorem nerveConeDiagram_leg {F : I ⥤ C} (c : Cone F) (i : I) :
    SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ nerveConeDiagram c) =
      ComposableArrows.mk₁ (c.π.app i) := by
  let e : (nerve (Join ConePointCat.{u} I)) _⦋1⦌ :=
    ComposableArrows.mk₁ (Join.edge (ULift.up 0 : ConePointCat.{u}) i)
  have h : ordinaryNerveConeLeg i ≫ nerveConeDiagram c =
      SSet.yonedaEquiv.symm e ≫
        nerveMap (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c)) := by
    rw [ordinaryNerveConeLeg, nerveConeDiagram_eq_join, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc, prod_comp, Iso.inv_hom_id, Category.id_comp, ← prod_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  rw [h, SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
  exact nerveMap_app_mk₁ (coneJoinExtension ((Functor.const ConePointCat.{u}).obj c))
    (Join.edge (ULift.up 0 : ConePointCat.{u}) i)

/-! ### Uniqueness of the cone diagram -/

/-- Two maps between nerves of small categories agree once they agree on every edge
`mk₁ φ`: both come from functors, since the nerve is fully faithful. -/
private theorem nerve_hom_ext_mk₁ {A : Type u} [SmallCategory A] {f g : nerve A ⟶ nerve C}
    (h : ∀ {x y : A} (φ : x ⟶ y), f.app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      g.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) : f = g := by
  obtain ⟨F, rfl⟩ := nerveFunctor.map_surjective (X := Cat.of A) (Y := Cat.of C) f
  obtain ⟨G, rfl⟩ := nerveFunctor.map_surjective (X := Cat.of A) (Y := Cat.of C) g
  have hobj : ∀ x : A, F.toFunctor.obj x = G.toFunctor.obj x := fun x ↦ by
    have := congrArg (fun Z : ComposableArrows C 1 ↦ Z.obj 0) (h (𝟙 x))
    simpa [nerveFunctor_map, nerveMap_app_mk₁] using this
  congr 1
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext hobj ?_
  intro x y φ
  have h' : ComposableArrows.mk₁ (F.toFunctor.map φ) =
      ComposableArrows.mk₁ (G.toFunctor.map φ) := by
    have := h φ
    rwa [nerveFunctor_map, nerveFunctor_map, nerveMap_app_mk₁, nerveMap_app_mk₁] at this
  have := Functor.congr_hom h' (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  simpa using this

/-- `N([0] ⋆ A) ⟶ Δ⁰ ⋆ N(A)`, the comparison through which `ordinaryNerveConeLeg` is defined. -/
private def leftConeNerveComparison (A : Type u) [SmallCategory A] :
    nerve (Join conePoint.{u} A) ⟶ simplicialJoin (Δ[0] : SSet.{u}) (nerve A) :=
  (nerveJoinIso conePoint.{u} A).hom ≫
    simplicialJoinBifunctor.map ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve A))

private theorem inclLeft_leftConeNerveComparison (A : Type u) [SmallCategory A] :
    nerveMap (Join.inclLeft conePoint.{u} A) ≫ leftConeNerveComparison A =
      (SSet.stdSimplex.isoNerve.{u} 0).inv ≫ simplicialJoinInl _ _ := by
  rw [leftConeNerveComparison, reassoc_of% conePoint_nerveJoinIso_inl,
    simplicialJoinInl_naturality]

private theorem inclRight_leftConeNerveComparison (A : Type u) [SmallCategory A] :
    nerveMap (Join.inclRight conePoint.{u} A) ≫ leftConeNerveComparison A =
      simplicialJoinInr _ _ := by
  rw [leftConeNerveComparison, reassoc_of% conePoint_nerveJoinIso_inr,
    simplicialJoinInr_naturality, Category.id_comp]

private instance (A : Type u) [SmallCategory A] : IsIso (leftConeNerveComparison A) := by
  have : IsIso (simplicialJoinBifunctor.map
      ((SSet.stdSimplex.isoNerve.{u} 0).inv ×ₘ 𝟙 (nerve A))) :=
    (simplicialJoinBifunctor.mapIso ((SSet.stdSimplex.isoNerve.{u} 0).symm.prod
      (Iso.refl (nerve A)))).isIso_hom
  rw [leftConeNerveComparison]
  infer_instance

private theorem nerveMap_comp_app_mk₁ {A B : Type u} [SmallCategory A] [SmallCategory B]
    {X : SSet.{u}} (G : A ⥤ B) (h : nerve B ⟶ X) {x y : A} (f : x ⟶ y) :
    (nerveMap G ≫ h).app (op ⦋1⦌) (ComposableArrows.mk₁ f : (nerve A) _⦋1⦌) =
      h.app (op ⦋1⦌) (ComposableArrows.mk₁ (G.map f) : (nerve B) _⦋1⦌) :=
  congrArg (fun z ↦ h.app (op ⦋1⦌) z) (nerveMap_app_mk₁ G f)

/-- A map from the left cone `Δ⁰ ⋆ N(I)` to the nerve of a small category is determined by
three pieces of data: the image of the cone point, the restriction to `N(I)`, and the image of
each leg `ordinaryNerveConeLeg i`. The left cone is the nerve of `[0] ⋆ I`, every morphism of
which is a morphism of `[0]`, a morphism of `I` or the unique morphism from the cone point to
some `i`, and a map of nerves is fixed by its values on edges. -/
theorem leftCone_nerve_hom_ext {g₁ g₂ : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C}
    (hl : simplicialJoinInl _ _ ≫ g₁ = simplicialJoinInl _ _ ≫ g₂)
    (hr : simplicialJoinInr _ _ ≫ g₁ = simplicialJoinInr _ _ ≫ g₂)
    (hleg : ∀ i : I, ordinaryNerveConeLeg i ≫ g₁ = ordinaryNerveConeLeg i ≫ g₂) :
    g₁ = g₂ := by
  rw [← cancel_epi (leftConeNerveComparison I)]
  apply nerve_hom_ext_mk₁
  intro x y φ
  induction φ with
  | left a b f =>
    have key : nerveMap (Join.inclLeft conePoint.{u} I) ≫ leftConeNerveComparison I ≫ g₁ =
        nerveMap (Join.inclLeft conePoint.{u} I) ≫ leftConeNerveComparison I ≫ g₂ := by
      rw [reassoc_of% inclLeft_leftConeNerveComparison,
        reassoc_of% inclLeft_leftConeNerveComparison, hl]
    have := congrArg (fun h ↦ h.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) key
    simpa only [nerveMap_comp_app_mk₁] using this
  | right a b f =>
    have key : nerveMap (Join.inclRight conePoint.{u} I) ≫ leftConeNerveComparison I ≫ g₁ =
        nerveMap (Join.inclRight conePoint.{u} I) ≫ leftConeNerveComparison I ≫ g₂ := by
      rw [reassoc_of% inclRight_leftConeNerveComparison,
        reassoc_of% inclRight_leftConeNerveComparison, hr]
    have := congrArg (fun h ↦ h.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) key
    simpa only [nerveMap_comp_app_mk₁] using this
  | edge c i =>
    obtain ⟨c⟩ := c
    obtain rfl : c = 0 := Subsingleton.elim _ _
    have e : ∀ g : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C,
        (leftConeNerveComparison I ≫ g).app (op ⦋1⦌)
            (ComposableArrows.mk₁ (Join.edge (ULift.up 0 : conePoint.{u}) i)) =
          SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ g) := by
      intro g
      rw [ordinaryNerveConeLeg, Category.assoc, Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [e, e, hleg]

/-- `nerveConeDiagram c` is characterized by its cone point `c.pt`, its restriction
`nerveMap F` to `N(I)` and its legs `c.π.app i`: any map `Δ⁰ ⋆ N(I) ⟶ N(C)` with these three
values equals it. -/
theorem eq_nerveConeDiagram {F : I ⥤ C} (c : Cone F)
    (g : simplicialJoin (Δ[0] : SSet.{u}) (nerve I) ⟶ nerve C)
    (hl : simplicialJoinInl _ _ ≫ g = SSet.yonedaEquiv.symm (nerveEquiv.symm c.pt))
    (hr : simplicialJoinInr _ _ ≫ g = nerveMap F)
    (hleg : ∀ i, SSet.yonedaEquiv (ordinaryNerveConeLeg i ≫ g) =
      ComposableArrows.mk₁ (c.π.app i)) :
    g = nerveConeDiagram c :=
  leftCone_nerve_hom_ext (by rw [hl, nerveConeDiagram_inl]) (by rw [hr, nerveConeDiagram_inr])
    (fun i ↦ SSet.yonedaEquiv.injective ((hleg i).trans (nerveConeDiagram_leg c i).symm))

private theorem nerveConeDiagram_eq_op {F : I ⥤ C} (c : Cone F) :
    nerveConeDiagram c = opNerveConeDiagram c :=
  (eq_nerveConeDiagram c (opNerveConeDiagram c) (opNerveConeDiagram_inl c)
    (opNerveConeDiagram_inr c) (opNerveConeDiagram_leg c)).symm

/-- The simplicial opposite of `nerveConeDiagram c` is the transported cocone diagram of `c.op`. -/
theorem opFunctor_map_nerveConeDiagram {F : I ⥤ C} (c : Cone F) :
    opFunctor.map (nerveConeDiagram c) = (simplicialLeftConeOpIso (nerve I)).hom ≫
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom := by
  rw [nerveConeDiagram_eq_op]
  exact opFunctor_map_opNerveConeDiagram c

/-- The actual opposite cocone of the cone diagram is the cocone diagram of `c.op`, reindexed
along `N(I)ᵒᵖ ≅ N(Iᵒᵖ)` and followed by `N(Cᵒᵖ) ≅ N(C)ᵒᵖ`. -/
theorem oppositeLimitConeDiagram_nerveConeDiagram {F : I ⥤ C} (c : Cone F) :
    oppositeLimitConeDiagram (nerveConeDiagram c) =
      simplicialJoinBifunctor.map ((nerveOpIso I).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        nerveCoconeDiagram c.op ≫ (nerveOpIso C).hom := by
  rw [nerveConeDiagram_eq_op]
  exact oppositeLimitConeDiagram_opNerveConeDiagram c

/-! ### Shape changes, products, pullbacks and final objects -/

/-- A cone over a diagram whose shape `J` is equivalent to a small category `I` is a limit
exactly when the nerve of its reindexing along `I ≌ J` is a Book limit diagram. -/
theorem isLimitDiagram_nerveConeDiagram_whisker_iff {J : Type*} [Category* J] (e : I ≌ J)
    {G : J ⥤ C} (c : Cone G) :
    IsLimitDiagram (nerveConeDiagram (c.whisker e.functor)) ↔ Nonempty (IsLimit c) :=
  (isLimitDiagram_nerveConeDiagram_iff _).trans
    ⟨fun ⟨h⟩ ↦ ⟨IsLimit.ofWhiskerEquivalence e h⟩, fun ⟨h⟩ ↦ ⟨IsLimit.whiskerEquivalence h e⟩⟩

/-- A fan is a product in the ordinary category exactly when its nerve is a Book product
diagram. -/
theorem isProductDiagram_nerveConeDiagram_iff {A : Type u} {f : A → C} (c : Fan f) :
    IsProductDiagram (nerveConeDiagram c) ↔ Nonempty (IsLimit c) :=
  isLimitDiagram_nerveConeDiagram_iff c

/-- A binary fan is a product in the ordinary category exactly when the nerve of the
corresponding fan indexed by `ULift WalkingPair` is a Book product diagram. -/
theorem isProductDiagram_nerveConeDiagram_binaryFan_iff {X Y : C} (c : BinaryFan X Y) :
    IsProductDiagram
        (nerveConeDiagram (c.whisker (Discrete.equivalence Equiv.ulift.{u}).functor)) ↔
      Nonempty (IsLimit c) :=
  isLimitDiagram_nerveConeDiagram_whisker_iff _ c

/-- A pullback cone is a pullback in the ordinary category exactly when the nerve of the
corresponding cone over `AsSmall WalkingCospan` is a Book limit diagram. -/
theorem isLimitDiagram_nerveConeDiagram_pullbackCone_iff {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    (c : PullbackCone f g) :
    IsLimitDiagram
        (nerveConeDiagram (c.whisker
          ((AsSmall.equiv (C := WalkingCospan)).symm : AsSmall.{u} WalkingCospan ≌ _).functor)) ↔
      Nonempty (IsLimit c) :=
  isLimitDiagram_nerveConeDiagram_whisker_iff _ c

/-- An object of an ordinary category is terminal exactly when it is a product of the empty
family in the nerve. Here the category need not be small. -/
theorem isProductDiagram_emptyProductCone_nerve_iff {D : Type*} [Category* D] (X : D) :
    IsProductDiagram (emptyProductCone (C := nerve D) (nerveEquiv.symm X)) ↔
      Nonempty (IsTerminal X) :=
  (isFinal_iff_isProductDiagram_emptyProductCone _).symm.trans
    (isFinal_nerve_iff_nonempty_isTerminal X)

end

end HigherToposTheory
