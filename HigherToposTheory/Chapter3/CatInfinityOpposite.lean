module

public import HigherToposTheory.Chapter3.CatInfinity
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The functor `C ↦ Cᵒᵖ` on `Cat_∞`

`catInfinityOpposite : Cat_∞ ⟶ Cat_∞` is the equivalence that sends an ∞-category to its opposite.
On edges it sends a functor `F` to `Fᵒᵖ`, up to homotopy (`areHomotopic_edge_catInfinityOpposite`).

## Method

The simplicial category `Cat_∞^Δ` has as mapping spaces the largest Kan complexes `K(C, D)` in
`Fun(C, D)`. Passing to opposites gives isomorphisms `K(C, D)ᵒᵖ ≅ K(Cᵒᵖ, Dᵒᵖ)`, so it is not a
simplicial functor on `Cat_∞^Δ`. It becomes one after geometric realization, since the realizations
of `X` and `Xᵒᵖ` are homeomorphic, compatibly with products (`realizationOpIso`). So there is a
simplicial functor `singularOpposite` on the simplicial category with the mapping spaces
`Sing |K(C, D)|`. The unit `K ⟶ Sing |K|` gives an equivalence from `Cat_∞^Δ` to it, and
`catInfinityOpposite` is the functor that corresponds to `singularOpposite` on homotopy coherent
nerves (`catInfinityOpposite_unit`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet Convexity
open LeanFormalizations.Quasicategories
open scoped Simplicial Convexity

universe u v

namespace HigherToposTheory

noncomputable section

/-! ### Realization of the opposite -/

private instance : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor

private instance : PreservesLimits opFunctor.{u} :=
  opEquivalence.toAdjunction.rightAdjoint_preservesLimits

/-- The monoidal structure of the opposite functor, from preservation of finite products. -/
instance opFunctorMonoidal : opFunctor.{u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

/-- The reversal of the vertices of a topological simplex. -/
private def simplexRev (n : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj n ⟶ SimplexCategory.toTop.{u}.obj n :=
  TopCat.uliftFunctor.map (TopCat.ofHom ⟨_, StdSimplex.continuous_map ℝ
    (Fin.rev : Fin (n.len + 1) → Fin (n.len + 1))⟩)

private theorem simplexRev_simplexRev (n : SimplexCategory) :
    simplexRev.{u} n ≫ simplexRev n = 𝟙 _ := by
  refine (TopCat.uliftFunctor.map_comp _ _).symm.trans ?_
  refine (congrArg TopCat.uliftFunctor.map ?_).trans (CategoryTheory.Functor.map_id _ _)
  ext x : 1
  change StdSimplex.map _ (StdSimplex.map _ x) = x
  rw [StdSimplex.map_map]
  exact (congrArg (StdSimplex.map · x) (funext Fin.rev_rev)).trans (StdSimplex.map_id x)

private theorem simplexRev_naturality {n m : SimplexCategory} (f : n ⟶ m) :
    SimplexCategory.toTop.{u}.map (SimplexCategory.rev.map f) ≫ simplexRev m =
      simplexRev n ≫ SimplexCategory.toTop.map f := by
  change TopCat.uliftFunctor.map _ ≫ _ = _ ≫ TopCat.uliftFunctor.map _
  rw [simplexRev, simplexRev, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg TopCat.uliftFunctor.map ?_
  ext x : 1
  change StdSimplex.map _ (StdSimplex.map _ x) = StdSimplex.map _ (StdSimplex.map _ x)
  rw [StdSimplex.map_map, StdSimplex.map_map]
  refine congrArg (StdSimplex.map · x) (funext fun i ↦ ?_)
  exact (Fin.rev_rev _)

private def singularRev (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (TopCat.toSSet.obj X).obj n ≃ (TopCat.toSSet.obj X).op.obj n where
  toFun x := opObjEquiv.symm (ULift.up (simplexRev n.unop ≫ x.down))
  invFun x := ULift.up (simplexRev n.unop ≫ (opObjEquiv x).down)
  left_inv x := by
    apply ULift.ext
    change simplexRev _ ≫ simplexRev _ ≫ x.down = x.down
    rw [← Category.assoc, simplexRev_simplexRev, Category.id_comp]
  right_inv x := by
    apply opObjEquiv.injective
    apply ULift.ext
    change simplexRev _ ≫ simplexRev _ ≫ (opObjEquiv x).down = (opObjEquiv x).down
    rw [← Category.assoc, simplexRev_simplexRev, Category.id_comp]

/-- Reversal of the topological simplices identifies the singular complex with its opposite. -/
private def singularOpIso : TopCat.toSSet.{u} ≅ TopCat.toSSet ⋙ opFunctor :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun n ↦ (singularRev X n).toIso) (by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro x
    apply opObjEquiv.injective
    apply ULift.ext
    change simplexRev m.unop ≫ SimplexCategory.toTop.map f.unop ≫ x.down =
      SimplexCategory.toTop.map (SimplexCategory.rev.map f.unop) ≫ simplexRev n.unop ≫ x.down
    rw [← Category.assoc, ← Category.assoc, simplexRev_naturality])) (by
    intro X Y f
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply opObjEquiv.injective
    apply ULift.ext
    exact (Category.assoc _ _ _).symm)

private abbrev R := cgGeometricRealization.{u}
private abbrev S := cgSingular.{u}

private def cgSingularOpIso : S.{u} ≅ S ⋙ opFunctor :=
  cgSingularIso ≪≫ Functor.isoWhiskerLeft cgForgetToTop singularOpIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight cgSingularIso.symm opFunctor

private def opRealizationAdjunction : opFunctor.{u} ⋙ R ⊣ S ⋙ opFunctor :=
  opEquivalence.toAdjunction.comp cgGeometricRealizationAdjunction

/-- The realization of the opposite of a simplicial set is homeomorphic to its realization. -/
def realizationOpIso : cgGeometricRealization.{u} ≅ opFunctor ⋙ cgGeometricRealization :=
  cgGeometricRealizationAdjunction.leftAdjointUniq
    (opRealizationAdjunction.ofNatIsoRight cgSingularOpIso.symm)

/-- The homeomorphism `|X| ≅ |Xᵒᵖ|` is compatible with products. -/
instance : NatTrans.IsMonoidal realizationOpIso.{u}.hom := inferInstance


/-! ### The opposite on functor quasicategories -/

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

private abbrev O := opFunctor.{u}

/-- The opposite of the function complex maps to the function complex of the opposites. -/
def oppositeFunctionComplexMap (X Y : SSet.{u}) :
    ((ihom X).obj Y).op ⟶ (ihom X.op).obj Y.op :=
  curry (μ opFunctor X ((ihom X).obj Y) ≫ opFunctor.map ((ihom.ev X).app Y))

/-- `oppositeFunctionComplexMap` in terms of families of maps. -/
theorem uncurry_oppositeFunctionComplexMap {X Y T : SSet.{u}} (f : T ⟶ (ihom X).obj Y) :
    uncurry (opFunctor.map f ≫ oppositeFunctionComplexMap X Y) =
      μ opFunctor X T ≫ opFunctor.map (uncurry f) := by
  rw [uncurry_natural_left, oppositeFunctionComplexMap, uncurry_curry, uncurry_eq,
    Functor.map_comp, ← μ_natural_right_assoc]

/-- On vertices, `oppositeFunctionComplexMap` is `f ↦ fᵒᵖ`. -/
theorem oppositeFunctionComplexMap_curry' {X Y : SSet.{u}} (f : X ⟶ Y) :
    ε opFunctor ≫ opFunctor.map (curry' f) ≫ oppositeFunctionComplexMap X Y =
      curry' (opFunctor.map f) := by
  apply uncurry_injective
  have h (A B : SSet.{u}) (g : A ⟶ B) : uncurry (curry' g) = (ρ_ A).hom ≫ g :=
    uncurry_curry _
  rw [uncurry_natural_left, uncurry_oppositeFunctionComplexMap, h, h, Functor.map_comp,
    Functor.LaxMonoidal.right_unitality opFunctor, Category.assoc, Category.assoc]

private theorem compositionTranspose_natural {X A A' B B' Y Z : SSet.{u}} (p : A ⟶ A')
    (q : B ⟶ B') (e : X ⊗ A' ⟶ Y) (e' : Y ⊗ B' ⟶ Z) :
    X ◁ (p ⊗ₘ q) ≫ (α_ X A' B').inv ≫ e ▷ B' ≫ e' =
      (α_ X A B).inv ≫ (X ◁ p ≫ e) ▷ B ≫ Y ◁ q ≫ e' := by
  simp only [comp_whiskerRight, Category.assoc]
  rw [← whisker_exchange_assoc, tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc]

private theorem compositionTranspose_op {X A B Y Z : SSet.{u}} (e : X ⊗ A ⟶ Y) (e' : Y ⊗ B ⟶ Z) :
    X.op ◁ μ opFunctor A B ≫ μ opFunctor X (A ⊗ B) ≫
        opFunctor.map ((α_ X A B).inv ≫ e ▷ B ≫ e') =
      (α_ _ _ _).inv ≫ (μ opFunctor X A ≫ opFunctor.map e) ▷ B.op ≫
        μ opFunctor Y B ≫ opFunctor.map e' := by
  simp only [Functor.map_comp, comp_whiskerRight, Category.assoc]
  rw [μ_natural_left_assoc]
  exact associativity_inv_assoc opFunctor X A B _

/-- `oppositeFunctionComplexMap` is compatible with composition. -/
theorem oppositeFunctionComplexMap_comp (X Y Z : SSet.{u}) :
    μ opFunctor _ _ ≫ opFunctor.map (MonoidalClosed.comp X Y Z) ≫
        oppositeFunctionComplexMap X Z =
      (oppositeFunctionComplexMap X Y ⊗ₘ oppositeFunctionComplexMap Y Z) ≫
        MonoidalClosed.comp X.op Y.op Z.op := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_oppositeFunctionComplexMap, uncurry_natural_left,
    comp_eq, comp_eq, uncurry_curry, uncurry_curry, compTranspose_eq, compTranspose_eq]
  have h (A B : SSet.{u}) : A.op ◁ oppositeFunctionComplexMap A B ≫ (ihom.ev A.op).app B.op =
      μ opFunctor A ((ihom A).obj B) ≫ opFunctor.map ((ihom.ev A).app B) := by
    rw [← uncurry_eq, oppositeFunctionComplexMap, uncurry_curry]
  refine (compositionTranspose_op _ _).trans (Eq.trans ?_
    (compositionTranspose_natural _ _ _ _).symm)
  exact congrArg₂ (fun a b ↦ (α_ _ _ _).inv ≫ a ▷ _ ≫ b) (h X Y).symm (h Y Z).symm

private instance : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor
    opEquivalence.toAdjunction

/-- `Fun(X, Y)ᵒᵖ` is isomorphic to `Fun(Xᵒᵖ, Yᵒᵖ)`. -/
instance (X Y : SSet.{u}) : IsIso (oppositeFunctionComplexMap X Y) := by
  have h : oppositeFunctionComplexMap X Y = (expComparison opFunctor X).app Y := by
    apply uncurry_injective
    rw [uncurry_expComparison, oppositeFunctionComplexMap, uncurry_curry,
      μ_of_cartesianMonoidalCategory]
    refine congrArg (· ≫ opFunctor.map ((ihom.ev X).app Y)) ?_
    exact IsIso.eq_inv_of_hom_inv_id (prodComparisonIso opFunctor X _).hom_inv_id
  rw [h]
  infer_instance

/-! ### The opposite functor on the realized simplicial category -/

/-- The opposite of a small quasicategory. -/
abbrev oppositeQuasicategory (C : SmallQuasicategory.{u}) : SmallQuasicategory.{u} :=
  ⟨C.1.op, @quasicategory_op _ C.2⟩

/-- Passing to opposite functors, on the functor quasicategories of the lifted objects. -/
def oppositeFunSpaceMap (C D : SmallQuasicategory.{u}) : (catInfinity.funSpace C D).op ⟶
    catInfinity.funSpace (oppositeQuasicategory C) (oppositeQuasicategory D) :=
  oppositeFunctionComplexMap (catInfinity.lift C) (catInfinity.lift D)

/-- `oppositeFunSpaceMap` is an isomorphism. -/
instance (C D : SmallQuasicategory.{u}) : IsIso (oppositeFunSpaceMap C D) :=
  inferInstanceAs (IsIso (oppositeFunctionComplexMap (catInfinity.lift C) (catInfinity.lift D)))

private theorem oppositeFunSpaceMap_curry' {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    ε opFunctor ≫ opFunctor.map (curry' ((SSet.uliftFunctor.{u + 1, u}).map f)) ≫
        oppositeFunSpaceMap C D =
      curry' ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f)) :=
  oppositeFunctionComplexMap_curry' _

private theorem oppositeFunSpaceMap_comp (C D E : SmallQuasicategory.{u}) :
    μ opFunctor _ _ ≫ opFunctor.map (MonoidalClosed.comp (catInfinity.lift C)
        (catInfinity.lift D) (catInfinity.lift E)) ≫ oppositeFunSpaceMap C E =
      (oppositeFunSpaceMap C D ⊗ₘ oppositeFunSpaceMap D E) ≫ MonoidalClosed.comp
        (catInfinity.lift (oppositeQuasicategory C)) (catInfinity.lift (oppositeQuasicategory D))
        (catInfinity.lift (oppositeQuasicategory E)) :=
  oppositeFunctionComplexMap_comp _ _ _

private theorem mapOp_le (C D : SmallQuasicategory.{u}) :
    ∃ t : (C ⟶[SSet.{u + 1}] D).op ⟶ (oppositeQuasicategory C ⟶[SSet.{u + 1}]
        oppositeQuasicategory D),
      t ≫ catInfinity.homInclusion (oppositeQuasicategory C) (oppositeQuasicategory D) =
        opFunctor.map (catInfinity.homInclusion C D) ≫
          oppositeFunSpaceMap C D := by
  let k : (C ⟶[SSet.{u + 1}] D).op ⟶
      catInfinity.funSpace (oppositeQuasicategory C) (oppositeQuasicategory D) :=
    opFunctor.map (catInfinity.homInclusion C D) ≫
      oppositeFunSpaceMap C D
  refine ⟨(equivalenceCoreLiftEquiv _ _).symm k ≫
    (catInfinity.homIsoEquivalenceCore _ _).inv, ?_⟩
  rw [Category.assoc, catInfinity.homIsoEquivalenceCore_inv_homInclusion]
  exact (equivalenceCoreLiftEquiv _ _).apply_symm_apply k

/-- Passing to opposite functors, on the mapping spaces of `Cat∞`. -/
def oppositeMappingMap (C D : SmallQuasicategory.{u}) :
    (C ⟶[SSet.{u + 1}] D).op ⟶
      (oppositeQuasicategory C ⟶[SSet.{u + 1}] oppositeQuasicategory D) :=
  (mapOp_le C D).choose

/-- `oppositeMappingMap` is the restriction of `oppositeFunSpaceMap` to the largest Kan
complexes. -/
theorem oppositeMappingMap_homInclusion (C D : SmallQuasicategory.{u}) :
    oppositeMappingMap C D ≫
        catInfinity.homInclusion (oppositeQuasicategory C) (oppositeQuasicategory D) =
      opFunctor.map (catInfinity.homInclusion C D) ≫
        oppositeFunSpaceMap C D :=
  (mapOp_le C D).choose_spec

private instance (C D : SmallQuasicategory.{u}) : Mono (oppositeMappingMap C D) := by
  have : Mono (oppositeMappingMap C D ≫
      catInfinity.homInclusion (oppositeQuasicategory C) (oppositeQuasicategory D)) := by
    rw [oppositeMappingMap_homInclusion]
    have : Mono (opFunctor.map (catInfinity.homInclusion C D)) := inferInstance
    exact mono_comp _ _
  exact mono_of_mono _ (catInfinity.homInclusion _ _)

/-- `oppositeMappingMap` is an isomorphism. -/
instance (C D : SmallQuasicategory.{u}) : IsIso (oppositeMappingMap C D) := by
  let D' := oppositeQuasicategory D
  let C' := oppositeQuasicategory C
  let j := catInfinity.homInclusion C' D'
  let φ := oppositeFunSpaceMap C D
  let I := opFunctorCompOpFunctorIso.{u + 1}
  let j' : (C' ⟶[SSet.{u + 1}] D') ⟶ (catInfinity.funSpace C D).op := j ≫ inv φ
  let g : (C' ⟶[SSet.{u + 1}] D').op ⟶ (C ⟶[SSet.{u + 1}] D) :=
    (equivalenceCoreLiftEquiv _ _).symm (opFunctor.map j' ≫ I.hom.app _) ≫
      (catInfinity.homIsoEquivalenceCore _ _).inv
  have hg : g ≫ catInfinity.homInclusion C D = opFunctor.map j' ≫ I.hom.app _ := by
    rw [Category.assoc, catInfinity.homIsoEquivalenceCore_inv_homInclusion]
    exact (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
  let r : (C' ⟶[SSet.{u + 1}] D') ⟶ (C ⟶[SSet.{u + 1}] D).op :=
    I.inv.app _ ≫ opFunctor.map g
  have hr : r ≫ oppositeMappingMap C D = 𝟙 _ := by
    rw [← cancel_mono j, Category.assoc, oppositeMappingMap_homInclusion, Category.id_comp]
    change (I.inv.app _ ≫ opFunctor.map g) ≫ _ = _
    rw [Category.assoc, ← Functor.map_comp_assoc, hg]
    have hI : opFunctor.map (I.hom.app (catInfinity.funSpace C D)) =
        I.hom.app (catInfinity.funSpace C D).op := rfl
    rw [Functor.map_comp, hI, Category.assoc]
    have hn := I.inv.naturality_assoc j' (I.hom.app _ ≫ φ)
    rw [Iso.inv_hom_id_app_assoc] at hn
    refine hn.symm.trans ?_
    change (j ≫ inv φ) ≫ φ = j
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have : IsSplitEpi (oppositeMappingMap C D) := ⟨⟨⟨r, hr⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

/-- The mapping map sends the point of `f` to the point of the opposite functor. -/
theorem homPointEquiv_oppositeMappingMap {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    ε opFunctor ≫ opFunctor.map (catInfinity.homPointEquiv C D f) ≫ oppositeMappingMap C D =
      catInfinity.homPointEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)
        (opFunctor.map f) := by
  rw [← cancel_mono (catInfinity.homInclusion _ _), Category.assoc, Category.assoc,
    oppositeMappingMap_homInclusion, catInfinity.homPointEquiv_homInclusion,
    ← Functor.map_comp_assoc, catInfinity.homPointEquiv_homInclusion]
  exact oppositeFunSpaceMap_curry' f

private theorem oppositeMappingMap_id (C : SmallQuasicategory.{u}) :
    ε opFunctor ≫ opFunctor.map (eId SSet.{u + 1} C) ≫ oppositeMappingMap C C =
      eId SSet.{u + 1} (oppositeQuasicategory C) := by
  rw [← catInfinity.homPointEquiv_id, homPointEquiv_oppositeMappingMap,
    ← catInfinity.homPointEquiv_id, CategoryTheory.Functor.map_id]

private theorem oppositeMappingMap_comp (C D E : SmallQuasicategory.{u}) :
    μ opFunctor _ _ ≫ opFunctor.map (eComp SSet.{u + 1} C D E) ≫ oppositeMappingMap C E =
      (oppositeMappingMap C D ⊗ₘ oppositeMappingMap D E) ≫
        eComp SSet.{u + 1} (oppositeQuasicategory C) (oppositeQuasicategory D)
          (oppositeQuasicategory E) := by
  rw [← cancel_mono (catInfinity.homInclusion _ _), Category.assoc, Category.assoc, Category.assoc,
    oppositeMappingMap_homInclusion, catInfinity.eComp_homInclusion, tensorHom_comp_tensorHom_assoc,
    ← Functor.map_comp_assoc, catInfinity.eComp_homInclusion, Functor.map_comp, Category.assoc,
    ← μ_natural_assoc, oppositeMappingMap_homInclusion, oppositeMappingMap_homInclusion,
    oppositeFunSpaceMap_comp, tensorHom_comp_tensorHom_assoc]

private theorem realizationOp_unit :
    ε R.{u} ≫ realizationOpIso.hom.app (𝟙_ SSet.{u}) = ε R ≫ R.map (ε opFunctor) := by
  rw [← comp_ε]
  exact NatTrans.IsMonoidal.unit (τ := realizationOpIso.{u}.hom)

private theorem realizationOp_tensor (X Y : SSet.{u}) :
    μ R.{u} X Y ≫ realizationOpIso.hom.app (X ⊗ Y) =
      (realizationOpIso.hom.app X ⊗ₘ realizationOpIso.hom.app Y) ≫
        μ R X.op Y.op ≫ R.map (μ opFunctor X Y) := by
  have h := NatTrans.IsMonoidal.tensor (τ := realizationOpIso.{u}.hom) X Y
  rw [comp_μ] at h
  exact h

private theorem realizationOp_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    R.map f ≫ realizationOpIso.hom.app Y = realizationOpIso.hom.app X ≫ R.map (opFunctor.map f) :=
  realizationOpIso.hom.naturality f

private theorem realizedOpposite_id (C : SmallQuasicategory.{u}) :
    (ε R ≫ R.map (eId SSet.{u + 1} C)) ≫
        realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap C C) =
      ε R ≫ R.map (eId SSet.{u + 1} (oppositeQuasicategory C)) := by
  rw [Category.assoc, ← Category.assoc (R.map _), realizationOp_naturality, Category.assoc,
    ← Category.assoc (ε R), realizationOp_unit, Category.assoc, ← oppositeMappingMap_id,
    Functor.map_comp, Functor.map_comp]

private theorem realizedOpposite_comp (C D E : SmallQuasicategory.{u}) :
    (μ R _ _ ≫ R.map (eComp SSet.{u + 1} C D E)) ≫
        realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap C E) =
      ((realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap C D)) ⊗ₘ
        (realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap D E))) ≫ μ R _ _ ≫
        R.map (eComp SSet.{u + 1} (oppositeQuasicategory C) (oppositeQuasicategory D)
          (oppositeQuasicategory E)) := by
  rw [Category.assoc, ← Category.assoc (R.map _), realizationOp_naturality, Category.assoc,
    ← Category.assoc (μ R _ _), realizationOp_tensor, ← tensorHom_comp_tensorHom,
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
    oppositeMappingMap_comp, Functor.map_comp, μ_natural_assoc]

/-- The opposite functor over compactly generated spaces. Since the realization of a simplicial
set is homeomorphic to the realization of its opposite, it is an enriched functor. -/
def realizedOpposite :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u + 1}
      (cgRealizationEnrichment SmallQuasicategory.{u})
      (cgRealizationEnrichment SmallQuasicategory.{u}) where
  obj C := oppositeQuasicategory (show SmallQuasicategory.{u} from C)
  map C D := realizationOpIso.hom.app _ ≫ cgGeometricRealization.map
    (oppositeMappingMap (show SmallQuasicategory.{u} from C) (show SmallQuasicategory.{u} from D))
  map_id C := realizedOpposite_id C
  map_comp C D E := realizedOpposite_comp C D E

/-- `Cat∞` with the singular complexes of the realizations of its mapping spaces. -/
def singularCatInfinitySimplicial : SmallSimplicialCategory.{u + 1} :=
  EnrichedCat.of SSet.{u + 1}
    (singularEnrichment (cgRealizationEnrichment SmallQuasicategory.{u}))

/-- The unit of the realization, as a functor out of `Cat∞`. -/
def catInfinityUnit : catInfinitySimplicial.{u} ⟶ singularCatInfinitySimplicial.{u} :=
  cgEnrichmentUnit SmallQuasicategory.{u}

/-- The opposite functor on the singular form of `Cat∞`. -/
def singularOpposite : singularCatInfinitySimplicial.{u} ⟶ singularCatInfinitySimplicial.{u} :=
  (enrichedFunctorTransport cgSingular realizedOpposite :
    EnrichedFunctor SSet.{u + 1}
      (singularEnrichment (cgRealizationEnrichment SmallQuasicategory.{u}))
      (singularEnrichment (cgRealizationEnrichment SmallQuasicategory.{u})))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
private theorem cgSingular_kanComplex (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    (cgSingular.obj Y).KanComplex := by
  let e := cgSingularIso.app Y
  have he : Fibration e.hom := (fibration_iff _).2 ((fibrations SSet.{u}).of_isIso _)
  exact @isFibrant_of_fibration _ _ _ _ _ _ _ e.hom he
    (singularSet_kanComplex (cgForgetToTop.obj Y))

private theorem singularCatInfinity_kanComplex (x y : singularCatInfinitySimplicial.{u}) :
    (x ⟶[SSet.{u + 1}] y).KanComplex :=
  cgSingular_kanComplex _

private instance : (simplicialNerveFunctor.obj singularCatInfinitySimplicial.{u}).Quasicategory :=
  @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} singularCatInfinitySimplicial.{u})
    _ _ singularCatInfinity_kanComplex

private theorem oppositeQuasicategory_oppositeQuasicategory (C : SmallQuasicategory.{u}) :
    oppositeQuasicategory (oppositeQuasicategory C) = C := by
  apply Subtype.ext
  refine CategoryTheory.Functor.ext (fun n ↦ rfl) fun n m f ↦ ?_
  change C.1.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op = _
  rw [SimplexCategory.rev_map_rev_map]
  rfl

private theorem catInfinityUnit_equivalence :
    categoricalEquivalences (simplicialNerveFunctor.map catInfinityUnit.{u}) := by
  have := singularCatInfinity_kanComplex.{u}
  have h : ∀ x y : catInfinitySimplicial.{u}, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    catInfinity.kanComplex_hom
  exact SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve catInfinityUnit).1
      (cgEnrichmentUnit_isGeometricEquivalence SmallQuasicategory.{u}))

private theorem singularOpposite_equivalence :
    categoricalEquivalences (simplicialNerveFunctor.map singularOpposite.{u}) := by
  have := singularCatInfinity_kanComplex.{u}
  refine SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
    ((SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve _).1 ?_)
  apply (EnrichedEquivalence.isEquivalence_iff _).mpr
  refine ⟨fun x y => ?_, ⟨fun y => ?_⟩⟩
  · change IsIso (toSimplicialGeometricHomotopyCategory.map (cgSingular.map
      (realizationOpIso.hom.app _ ≫ cgGeometricRealization.map (oppositeMappingMap
        (show SmallQuasicategory.{u} from x) (show SmallQuasicategory.{u} from y)))))
    infer_instance
  · let y' : SmallQuasicategory.{u} := y
    refine ⟨ForgetEnrichment.of _ (oppositeQuasicategory y'), ⟨eqToIso ?_⟩⟩
    exact oppositeQuasicategory_oppositeQuasicategory y'

private theorem exists_catInfinityOpposite : ∃ r : catInfinity.{u} ⟶ catInfinity.{u},
    categoricalEquivalences r ∧
    AreHomotopic (r ≫ simplicialNerveFunctor.map catInfinityUnit)
      (simplicialNerveFunctor.map catInfinityUnit ≫
        simplicialNerveFunctor.map singularOpposite.{u}) := by
  obtain ⟨g, hg₁, hg₂⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityUnit_equivalence.{u}
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨_, hg₂, hg₁⟩
  have h₂ : AreHomotopic (g ≫ simplicialNerveFunctor.map catInfinityUnit.{u}) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg₂
  refine ⟨simplicialNerveFunctor.map catInfinityUnit ≫
    simplicialNerveFunctor.map singularOpposite.{u} ≫ g,
    categoricalEquivalences.comp_mem _ _ catInfinityUnit_equivalence
      (categoricalEquivalences.comp_mem _ _ singularOpposite_equivalence hg), ?_⟩
  simpa only [Category.assoc, Category.comp_id] using
    h₂.comp_left (simplicialNerveFunctor.map catInfinityUnit ≫
      simplicialNerveFunctor.map singularOpposite.{u})

/-- The opposite functor `C ↦ Cᵒᵖ` on `Cat∞`. -/
def catInfinityOpposite : catInfinity.{u} ⟶ catInfinity.{u} :=
  exists_catInfinityOpposite.choose

/-- The opposite functor is an equivalence of ∞-categories. -/
theorem catInfinityOpposite_equivalence : categoricalEquivalences catInfinityOpposite.{u} :=
  exists_catInfinityOpposite.choose_spec.1

/-- The opposite functor corresponds to the strict opposite functor on the simplicial category
of singular complexes of the realized mapping spaces. This determines it up to homotopy. -/
theorem catInfinityOpposite_unit :
    AreHomotopic (catInfinityOpposite ≫ simplicialNerveFunctor.map catInfinityUnit)
      (simplicialNerveFunctor.map catInfinityUnit ≫
        simplicialNerveFunctor.map singularOpposite.{u}) :=
  exists_catInfinityOpposite.choose_spec.2

private theorem realizationOp_one :
    realizationOpIso.hom.app (𝟙_ SSet.{u}) = R.map (ε opFunctor) :=
  (cancel_epi (ε R)).1 realizationOp_unit

private theorem singularOpposite_vertex {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    (cgSingular.map (realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap C D))).app (op ⦋0⦌)
        ((cgGeometricRealizationAdjunction.unit.app _).app (op ⦋0⦌)
          ((catInfinity.homVertexEquiv C D).symm f)) =
      (cgGeometricRealizationAdjunction.unit.app _).app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
          (opFunctor.map f)) := by
  let p := catInfinity.homPointEquiv C D f
  let η := cgGeometricRealizationAdjunction.{u + 1}.unit
  have h : p ≫ η.app _ ≫
        cgSingular.map (realizationOpIso.hom.app _ ≫ R.map (oppositeMappingMap C D)) =
      catInfinity.homPointEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)
        (opFunctor.map f) ≫ η.app _ := by
    rw [← homPointEquiv_oppositeMappingMap]
    change p ≫ _ = (ε opFunctor ≫ opFunctor.map p ≫ oppositeMappingMap C D) ≫ _
    have h₁ := η.naturality p
    have h₂ := η.naturality (ε opFunctor ≫ opFunctor.map p ≫ oppositeMappingMap C D)
    change p ≫ η.app _ = η.app _ ≫ cgSingular.map (R.map p) at h₁
    change (ε opFunctor ≫ opFunctor.map p ≫ oppositeMappingMap C D) ≫ η.app _ =
      η.app _ ≫ cgSingular.map (R.map _) at h₂
    rw [← Category.assoc, h₁, h₂, Category.assoc, ← Functor.map_comp, ← Category.assoc,
      realizationOp_naturality, realizationOp_one, Category.assoc]
    simp only [Functor.map_comp]
    rfl
  exact congrArg (SSet.unitHomEquiv _) h

private theorem edge_unit_opposite {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    ((catInfinity.edgeEquiv C D).symm f).val ≫ simplicialNerveFunctor.map catInfinityUnit ≫
        simplicialNerveFunctor.map singularOpposite =
      ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
        (opFunctor.map f)).val ≫ simplicialNerveFunctor.map catInfinityUnit := by
  let a := (catInfinity.edgeEquiv C D).symm f
  let b := (catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
    (opFunctor.map f)
  have ha : coherentNerveEdgeEquiv _ _ a = (catInfinity.homVertexEquiv C D).symm f :=
    (coherentNerveEdgeEquiv _ _).apply_symm_apply _
  have hb : coherentNerveEdgeEquiv _ _ b = (catInfinity.homVertexEquiv _ _).symm
      (opFunctor.map f) := (coherentNerveEdgeEquiv _ _).apply_symm_apply _
  have h : (a.map catInfinityUnit).map singularOpposite = b.map catInfinityUnit := by
    apply (coherentNerveEdgeEquiv _ _).injective
    refine (coherentNerveEdgeEquiv_naturality _ _).trans ?_
    refine (congrArg _ (coherentNerveEdgeEquiv_naturality _ _)).trans ?_
    refine Eq.trans ?_ (coherentNerveEdgeEquiv_naturality catInfinityUnit b).symm
    rw [ha, hb]
    exact singularOpposite_vertex f
  exact congrArg Subtype.val h

/-- On edges, `catInfinityOpposite` sends a functor to the opposite functor. -/
theorem areHomotopic_edge_catInfinityOpposite {C D : SmallQuasicategory.{u}} (f : C.1 ⟶ D.1) :
    AreHomotopic (((catInfinity.edgeEquiv C D).symm f).val ≫ catInfinityOpposite)
      ((catInfinity.edgeEquiv (oppositeQuasicategory C) (oppositeQuasicategory D)).symm
        (opFunctor.map f)).val := by
  obtain ⟨g, hg₁, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityUnit_equivalence.{u}
  have h₁ : AreHomotopic (simplicialNerveFunctor.map catInfinityUnit.{u} ≫ g) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg₁
  have key := (catInfinityOpposite_unit.{u}.comp_left
    ((catInfinity.edgeEquiv C D).symm f).val).comp_right g
  rw [edge_unit_opposite] at key
  have hr (e : (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.{u}) :
      AreHomotopic ((e ≫ simplicialNerveFunctor.map catInfinityUnit) ≫ g) e := by
    simpa only [Category.assoc, Category.comp_id] using h₁.comp_left e
  refine (hr _).symm.trans (AreHomotopic.trans ?_ (hr _))
  simpa only [Category.assoc] using key

end

end HigherToposTheory
