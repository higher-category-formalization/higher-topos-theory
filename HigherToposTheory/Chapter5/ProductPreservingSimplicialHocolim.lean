module

public import HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
public import HigherToposTheory.Chapter5.ProductPreservingDiagramEquivalence

import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.ExactColimits
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Homotopy colimits of simplicial objects in product-preserving diagrams

[HTT Proposition 5.5.9.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=543) and
[HTT Lemma 5.5.9.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=543)
(April 9, 2017, printed pp. 525–526).

Let `C` be a small category with finite products and let `Diagram C` denote the full
subcategory of `C ⥤ SSet.{u}` spanned by the strictly finite-product-preserving
functors, endowed with the combinatorial simplicial model structure of Proposition 5.5.9.1
(`ProductPreservingDiagramModel.modelCategory`).

For every simplicial object `F : SimplexCategoryᵒᵖ ⥤ Diagram C`:
- The pointwise diagonal `diagonalObj F : Diagram C` strictly preserves finite products.
- Every projectively cofibrant simplicial diagram `P : SimplexCategoryᵒᵖ ⥤ Diagram C` has
  weak-equivalence augmentation `augmentation P : diagonalObj P ⟶ strictColimit P`.
- **Proposition 5.5.9.14**: the canonical comparison morphism
  `gamma F : homotopyColimit F ⟶ (toStrictHomotopyCategory C).obj (diagonalObj F)`
  in `StrictHomotopyCategory C` (factoring through the diagonal augmentation and
  projective-resolution legs as in Corollary A.2.9.30) is an isomorphism, and the same
  holds for any projectively cofibrant replacement `p : P ⟶ F` (`isIso_gammaOf`).
- **Lemma 5.5.9.15**: for every object `c : C`, evaluation at `c` preserves homotopy
  colimits of simplicial objects: any projectively cofibrant replacement `q : Q ⟶ evalDiagram F c`
  lifts along any levelwise trivial Kan fibration `p : P ⟶ F` (`exists_evalLift_of_trivialKanFibration`),
  and for any projectively cofibrant replacements `p : P ⟶ F` and `q : Q ⟶ evalDiagram F c` with
  a lift `l : Q ⟶ evalDiagram P c`, the induced lifted-colimit comparison
  `Limits.colimMap l ≫ colimitEvalComparison P c : colimit Q ⟶ (strictColimit P).obj.obj c`
  is a geometric weak equivalence (`colimitEvalLift_weakEquivalence`), transfers to an isomorphism
  in `KanHomotopyCategory` (`isIso_colimitEvalLift`), and genuinely makes the commutative square
  of HTT p. 526 commute with `bisimplicialGammaOf q hQ` and `(derivedEval c).map (gammaOf p hP)`
  (`colimitEvalLift_comp_gammaOf`). In canonical resolution coordinates, `evalHocolimComparison F c`
  fits into the commutative square with `BisimplicialDiagonal.gamma (evalDiagram F c)` and
  `(derivedEval c).map (gamma F)` and is an isomorphism (`isIso_evalHocolimComparison`).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open HigherToposTheory.ProductPreservingDiagramModel
open LeanFormalizations.Quasicategories (toKanHomotopyCategory KanHomotopyCategory)
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.ProductPreservingSimplicialHocolim

noncomputable section

variable {C : Type u} [SmallCategory C]

/-! ### Simplicial objects in `Diagram C` and their pointwise diagonal -/

/-- Simplicial objects in the category of strictly finite-product-preserving diagrams. -/
abbrev SimplicialDiagram (C : Type u) [SmallCategory C] :=
  SimplexCategoryᵒᵖ ⥤ Diagram C

/-- Universe-lifted simplicial indexing used by the projective diagram model structure. -/
abbrev SmallSimplicialDiagram (C : Type u) [SmallCategory C] :=
  BisimplicialDiagonal.SmallIndex.{u} ⥤ Diagram C

/-- Reindexing equivalence between `SimplexCategoryᵒᵖ`-indexed and `SmallIndex`-indexed diagrams
in `Diagram C`. -/
@[expose] def reindexStrict : SimplicialDiagram C ≌ SmallSimplicialDiagram C :=
  (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft

/-- Evaluation of a simplicial object of `Diagram C` at an object `c : C`, yielding a
bisimplicial set. -/
@[expose] def evalDiagram (F : SimplicialDiagram C) (c : C) : BisimplicialDiagonal.Diagram.{u} :=
  F ⋙ inclusion C ⋙ (CategoryTheory.evaluation C SSet.{u}).obj c

/-- The functorial action of evaluating a morphism of simplicial objects of `Diagram C` at `c`. -/
@[expose] def evalDiagramMap {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    evalDiagram F c ⟶ evalDiagram G c :=
  Functor.whiskerRight f (inclusion C ⋙ (CategoryTheory.evaluation C SSet.{u}).obj c)

/-- Explicit diagonal-to-colimit augmentation on a bisimplicial set `D : SimplexCategoryᵒᵖ ⥤ SSet.{u}`:
in degree `n`, it is the `n`-th colimit structure map `(colimit.ι D n).app n`. -/
@[expose] def diagAugmentation (D : BisimplicialDiagonal.Diagram.{u}) :
    BisimplicialDiagonal.diagonal.obj D ⟶ colimit D where
  app n := (colimit.ι D n).app n
  naturality {m n} a := by
    change (D.map a).app m ≫ (D.obj n).map a ≫ (colimit.ι D n).app n =
      (colimit.ι D m).app m ≫ (colimit D).map a
    rw [NatTrans.naturality, ← Category.assoc, ← NatTrans.comp_app, colimit.w]

private theorem realizationIso_comp_diagAugmentation (D : BisimplicialDiagonal.Diagram.{u}) :
    (BisimplicialDiagonal.realizationIso D).hom ≫ diagAugmentation D =
      BisimplicialDiagonal.realizationToColimit D := by
  apply coend.hom_ext
  intro m
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, a⟩
  rw [BisimplicialDiagonal.realizationToColimit_representative]
  change (colimit.ι D n).app n
      (((coend.ι (BisimplicialDiagonal.realizationWeight D) m ≫
        (BisimplicialDiagonal.realizationIso D).hom).app n) (x, a)) = _
  rw [BisimplicialDiagonal.realizationIso_hom_representative]
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, colimit.w]

private theorem diagAugmentation_naturality {X Y : BisimplicialDiagonal.Diagram.{u}} (g : X ⟶ Y) :
    BisimplicialDiagonal.diagonal.map g ≫ diagAugmentation Y =
      diagAugmentation X ≫ Limits.colimMap g := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  change (colimit.ι Y n).app n ((g.app n).app n x) =
    (Limits.colimMap g).app n ((colimit.ι X n).app n x)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Limits.ι_colimMap g n) n) x).symm

/-- The pointwise diagonal of a simplicial object of `Diagram C`, as an ambient diagram
`C ⥤ SSet.{u}`. -/
@[expose] def diagonalFunctor (F : SimplicialDiagram C) : C ⥤ SSet.{u} where
  obj c := BisimplicialDiagonal.diagonal.obj (evalDiagram F c)
  map {c₁ c₂} g :=
    BisimplicialDiagonal.diagonal.map
      (Functor.whiskerLeft (F ⋙ inclusion C) ((CategoryTheory.evaluation C SSet.{u}).map g))
  map_id c := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (((F.obj n).obj).map (𝟙 c)).app n x = x
    rw [(F.obj n).obj.map_id]
    rfl
  map_comp {c₁ c₂ c₃} g h := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    change (((F.obj n).obj).map (g ≫ h)).app n x =
      (((F.obj n).obj).map h).app n ((((F.obj n).obj).map g).app n x)
    rw [(F.obj n).obj.map_comp]
    rfl

/-- The pointwise diagonal of a simplicial object of `Diagram C` strictly preserves finite
products. -/
theorem preservesFiniteProducts_diagonalFunctor (F : SimplicialDiagram C) :
    PreservesFiniteProducts (diagonalFunctor F) := by
  constructor
  intro k
  constructor
  intro K
  apply Limits.preservesLimit_of_evaluation
  intro n
  have heq : diagonalFunctor F ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n =
      (F.obj n).obj ⋙ (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by simp; rfl)
  let : PreservesFiniteProducts (F.obj n).obj := (F.obj n).property
  have : PreservesLimit K ((F.obj n).obj ⋙
      (CategoryTheory.evaluation SimplexCategoryᵒᵖ (Type u)).obj n) := inferInstance
  exact Limits.preservesLimit_of_natIso K (eqToIso heq.symm)

/-- The pointwise diagonal `|F|` as an object of `Diagram C`. -/
@[expose] def diagonalObj (F : SimplicialDiagram C) : Diagram C :=
  ⟨diagonalFunctor F, preservesFiniteProducts_diagonalFunctor F⟩

/-- The pointwise diagonal functor `SimplicialDiagram C ⥤ Diagram C`. -/
@[expose] def diagonal : SimplicialDiagram C ⥤ Diagram C where
  obj := diagonalObj
  map {F G} f :=
    ObjectProperty.homMk
      { app c := BisimplicialDiagonal.diagonal.map (evalDiagramMap f c)
        naturality {c₁ c₂} g := by
          apply NatTrans.ext
          funext n
          apply ConcreteCategory.hom_ext
          intro x
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app ((f.app n).hom.naturality g) n) x }
  map_id F := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext n
    rfl
  map_comp f g := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext c
    apply NatTrans.ext
    funext n
    rfl

/-- Componentwise, the diagonal functor on `SimplicialDiagram C` agrees definitionally with
`BisimplicialDiagonal.diagonal`. -/
@[simp]
theorem diagonal_obj_app (F : SimplicialDiagram C) (c : C) :
    (diagonal.obj F).obj.obj c = BisimplicialDiagonal.diagonal.obj (evalDiagram F c) := rfl

@[simp]
theorem diagonal_map_app {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    ((diagonal.map f).hom).app c = BisimplicialDiagonal.diagonal.map (evalDiagramMap f c) := rfl

/-! ### Colimits in `Diagram C` via reflection -/

section Colimits

variable [HasFiniteProducts C]

/-- The reflection counit is an isomorphism because `inclusion C` is fully faithful. -/
@[expose] def reflectionCounitIso (X : Diagram C) :
    reflection.obj ((inclusion C).obj X) ≅ X :=
  asIso ((reflectionAdjunction (C := C)).counit.app X)

private theorem reflectionCounitIso_inv_naturality {X Y : Diagram C} (f : X ⟶ Y) :
    f ≫ (reflectionCounitIso Y).inv =
      (reflectionCounitIso X).inv ≫ reflection.map ((inclusion C).map f) := by
  rw [← Category.id_comp (f ≫ _), ← (reflectionCounitIso X).inv_hom_id, Category.assoc]
  congr 1
  have hnat : reflection.map ((inclusion C).map f) ≫ (reflectionAdjunction (C := C)).counit.app Y =
      (reflectionAdjunction (C := C)).counit.app X ≫ f := by
    simpa only [Functor.comp_map, Functor.id_map] using (reflectionAdjunction (C := C)).counit.naturality f
  change (reflectionAdjunction (C := C)).counit.app X ≫ f ≫ (reflectionCounitIso Y).inv = _
  rw [← Category.assoc, ← hnat, Category.assoc]
  change reflection.map ((inclusion C).map f) ≫ (reflectionCounitIso Y).hom ≫
      (reflectionCounitIso Y).inv = _
  rw [(reflectionCounitIso Y).hom_inv_id, Category.comp_id]

/-- The colimit in `Diagram C` of a simplicial diagram `F`, constructed by reflecting the
ambient colimit in `C ⥤ SSet.{u}`. -/
abbrev strictColimit (F : SimplicialDiagram C) : Diagram C :=
  reflection.obj (colimit (F ⋙ inclusion C))

/-- The `n`-th colimit structure morphism `F.obj n ⟶ strictColimit F` in `Diagram C`. -/
@[expose] def strictColimitι (F : SimplicialDiagram C) (n : SimplexCategoryᵒᵖ) :
    F.obj n ⟶ strictColimit F :=
  (reflectionCounitIso (F.obj n)).inv ≫
    reflection.map (colimit.ι (F ⋙ inclusion C) n)

private theorem strictColimitι_naturality (F : SimplicialDiagram C)
    {m n : SimplexCategoryᵒᵖ} (a : m ⟶ n) :
    F.map a ≫ strictColimitι F n = strictColimitι F m := by
  dsimp only [strictColimitι]
  rw [← Category.assoc, reflectionCounitIso_inv_naturality (F.map a), Category.assoc,
    ← reflection.map_comp]
  exact congrArg (fun g ↦ _ ≫ reflection.map g) (colimit.w (F ⋙ inclusion C) a)

/-- The canonical colimit cocone for `F` in `Diagram C` with apex `strictColimit F`. -/
@[expose] def strictColimitCocone (F : SimplicialDiagram C) : Cocone F where
  pt := strictColimit F
  ι :=
    { app := strictColimitι F
      naturality := fun _ _ a ↦ by
        change F.map a ≫ strictColimitι F _ = strictColimitι F _ ≫ 𝟙 (strictColimit F)
        rw [Category.comp_id]
        exact strictColimitι_naturality F a }

set_option backward.isDefEq.respectTransparency false in
/-- `strictColimitCocone F` is indeed a colimit cocone in `Diagram C`. -/
def strictColimitIsColimit (F : SimplicialDiagram C) : IsColimit (strictColimitCocone F) where
  desc s :=
    reflection.map (colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s)) ≫
      (reflectionAdjunction (C := C)).counit.app s.pt
  fac s n := by
    dsimp only [strictColimitCocone, strictColimitι]
    rw [Category.assoc, ← Category.assoc (reflection.map _), ← reflection.map_comp,
      colimit.ι_desc]
    have hnat : reflection.map ((inclusion C).map (s.ι.app n)) ≫
        (reflectionAdjunction (C := C)).counit.app s.pt =
        (reflectionAdjunction (C := C)).counit.app (F.obj n) ≫ s.ι.app n :=
      (reflectionAdjunction (C := C)).counit.naturality (s.ι.app n)
    change (reflectionCounitIso (F.obj n)).inv ≫
      reflection.map ((inclusion C).map (s.ι.app n)) ≫
      (reflectionAdjunction (C := C)).counit.app s.pt = s.ι.app n
    rw [hnat]
    change (reflectionCounitIso (F.obj n)).inv ≫ (reflectionCounitIso (F.obj n)).hom ≫
      s.ι.app n = s.ι.app n
    rw [(reflectionCounitIso (F.obj n)).inv_hom_id_assoc]
  uniq s m hm := by
    apply ((reflectionAdjunction (C := C)).homEquiv (colimit (F ⋙ inclusion C)) s.pt).injective
    apply colimit.hom_ext
    intro n
    have hL : (reflectionAdjunction (C := C)).homEquiv (colimit (F ⋙ inclusion C)) s.pt m =
        (reflectionAdjunction (C := C)).unit.app (colimit (F ⋙ inclusion C)) ≫ (inclusion C).map m :=
      Adjunction.homEquiv_unit _ _ _ _
    have hR : (reflectionAdjunction (C := C)).homEquiv (colimit (F ⋙ inclusion C)) s.pt
        (reflection.map (colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s)) ≫
          (reflectionAdjunction (C := C)).counit.app s.pt) =
        colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp,
        ← Category.assoc ((reflectionAdjunction (C := C)).unit.app _)]
      have hnat := ((reflectionAdjunction (C := C)).unit.naturality
        (colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s))).symm
      change (reflectionAdjunction (C := C)).unit.app (colimit (F ⋙ inclusion C)) ≫
        (inclusion C).map (reflection.map
          (colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s))) =
        colimit.desc (F ⋙ inclusion C) ((inclusion C).mapCocone s) ≫
          (reflectionAdjunction (C := C)).unit.app ((inclusion C).obj s.pt) at hnat
      rw [hnat, Category.assoc]
      have htri := (reflectionAdjunction (C := C)).right_triangle_components s.pt
      rw [htri]
      exact Category.comp_id _
    rw [hL, hR, colimit.ι_desc]
    change colimit.ι (F ⋙ inclusion C) n ≫
      (reflectionAdjunction (C := C)).unit.app (colimit (F ⋙ inclusion C)) ≫
      (inclusion C).map m = (inclusion C).map (s.ι.app n)
    have hnat_ι : colimit.ι (F ⋙ inclusion C) n ≫
        (reflectionAdjunction (C := C)).unit.app (colimit (F ⋙ inclusion C)) =
        (reflectionAdjunction (C := C)).unit.app ((inclusion C).obj (F.obj n)) ≫
          (inclusion C).map (reflection.map (colimit.ι (F ⋙ inclusion C) n)) :=
      (reflectionAdjunction (C := C)).unit.naturality (colimit.ι (F ⋙ inclusion C) n)
    rw [← Category.assoc, hnat_ι, Category.assoc, ← Functor.map_comp]
    have h1 := hm n
    dsimp only [strictColimitCocone, strictColimitι] at h1
    have h2 : reflection.map (colimit.ι (F ⋙ inclusion C) n) ≫ m =
        (reflectionAdjunction (C := C)).counit.app (F.obj n) ≫ s.ι.app n := by
      have h2' := congrArg ((reflectionCounitIso (F.obj n)).hom ≫ ·) h1
      rw [← Category.assoc, ← Category.assoc, (reflectionCounitIso (F.obj n)).hom_inv_id,
        Category.id_comp] at h2'
      exact h2'
    rw [h2, Functor.map_comp, ← Category.assoc]
    have htri := (reflectionAdjunction (C := C)).right_triangle_components (F.obj n)
    rw [htri]
    exact Category.id_comp _

/-- Functoriality of `strictColimit` on morphisms in `SimplicialDiagram C`. -/
@[expose] def strictColimitMap {F G : SimplicialDiagram C} (f : F ⟶ G) :
    strictColimit F ⟶ strictColimit G :=
  reflection.map (Limits.colimMap (Functor.whiskerRight f (inclusion C)))

@[simp]
theorem strictColimitι_comp_map {F G : SimplicialDiagram C} (f : F ⟶ G)
    (n : SimplexCategoryᵒᵖ) :
    strictColimitι F n ≫ strictColimitMap f = f.app n ≫ strictColimitι G n := by
  dsimp only [strictColimitι, strictColimitMap]
  rw [Category.assoc, ← reflection.map_comp, Limits.ι_colimMap]
  change (reflectionCounitIso (F.obj n)).inv ≫
    reflection.map ((inclusion C).map (f.app n) ≫ colimit.ι (G ⋙ inclusion C) n) = _
  rw [reflection.map_comp, ← Category.assoc, ← reflectionCounitIso_inv_naturality (f.app n),
    Category.assoc]

theorem strictColimitMap_id (F : SimplicialDiagram C) :
    strictColimitMap (𝟙 F) = 𝟙 (strictColimit F) := by
  dsimp only [strictColimitMap, strictColimit]
  have h1 : Limits.colimMap (Functor.whiskerRight (𝟙 F) (inclusion C)) = 𝟙 _ := by
    apply colimit.hom_ext
    intro n
    simp
  rw [h1, reflection.map_id]

theorem strictColimitMap_comp {F G H : SimplicialDiagram C} (f : F ⟶ G) (g : G ⟶ H) :
    strictColimitMap (f ≫ g) = strictColimitMap f ≫ strictColimitMap g := by
  dsimp only [strictColimitMap]
  rw [Functor.whiskerRight_comp, ← reflection.map_comp]
  congr 1
  apply colimit.hom_ext
  intro n
  simp

/-- The canonical evaluation comparison `colimit (evalDiagram F c) ⟶ (strictColimit F).obj.obj c`
induced by the colimit structure maps in `Diagram C`. -/
@[expose] def colimitEvalComparison (F : SimplicialDiagram C) (c : C) :
    colimit (evalDiagram F c) ⟶ (strictColimit F).obj.obj c :=
  colimit.desc (evalDiagram F c)
    { pt := (strictColimit F).obj.obj c
      ι :=
        { app n := ((strictColimitι F n).hom).app c
          naturality {m n} a := by
            have h := congrArg (fun g : F.obj m ⟶ strictColimit F ↦ g.hom.app c)
              (strictColimitι_naturality F a)
            change (evalDiagram F c).map a ≫ ((strictColimitι F n).hom).app c =
              ((strictColimitι F m).hom).app c ≫ 𝟙 _
            rw [Category.comp_id]
            exact h } }

theorem colimitEvalComparison_naturality {F G : SimplicialDiagram C} (f : F ⟶ G) (c : C) :
    Limits.colimMap (evalDiagramMap f c) ≫ colimitEvalComparison G c =
      colimitEvalComparison F c ≫ ((strictColimitMap f).hom).app c := by
  apply colimit.hom_ext
  intro n
  have hL : colimit.ι (evalDiagram F c) n ≫
      Limits.colimMap (evalDiagramMap f c) ≫ colimitEvalComparison G c =
      ((f.app n ≫ strictColimitι G n).hom).app c := by
    rw [← Category.assoc, Limits.ι_colimMap, Category.assoc]
    dsimp only [colimitEvalComparison]
    rw [colimit.ι_desc]
    rfl
  have hR : colimit.ι (evalDiagram F c) n ≫
      colimitEvalComparison F c ≫ ((strictColimitMap f).hom).app c =
      ((strictColimitι F n ≫ strictColimitMap f).hom).app c := by
    rw [← Category.assoc]
    dsimp only [colimitEvalComparison]
    rw [colimit.ι_desc]
    rfl
  rw [hL, hR, strictColimitι_comp_map f n]

private theorem augmentation_app_eq (F : SimplicialDiagram C) (c : C) (n : SimplexCategoryᵒᵖ) :
    ((diagAugmentation (evalDiagram F c) ≫ colimitEvalComparison F c).app n) =
      (((strictColimitι F n).hom).app c).app n := by
  change (colimit.ι (evalDiagram F c) n).app n ≫ (colimitEvalComparison F c).app n = _
  rw [← NatTrans.comp_app]
  dsimp only [colimitEvalComparison]
  rw [colimit.ι_desc]

/-- On diagonal simplices, the augmentation `|F| ⟶ strictColimit F` in `Diagram C` is given by
the `n`-th colimit structure map in simplicial degree `n`. -/
@[expose] def augmentation (F : SimplicialDiagram C) : diagonal.obj F ⟶ strictColimit F :=
  ObjectProperty.homMk
    { app c := diagAugmentation (evalDiagram F c) ≫ colimitEvalComparison F c
      naturality {c₁ c₂} g := by
        apply NatTrans.ext
        funext n
        have h1 := augmentation_app_eq F c₁ n
        have h2 := augmentation_app_eq F c₂ n
        change (((F.obj n).obj).map g).app n ≫
            ((diagAugmentation (evalDiagram F c₂) ≫ colimitEvalComparison F c₂).app n) =
          ((diagAugmentation (evalDiagram F c₁) ≫ colimitEvalComparison F c₁).app n) ≫
            (((strictColimit F).obj).map g).app n
        rw [h1, h2]
        exact NatTrans.congr_app ((strictColimitι F n).hom.naturality g) n }

@[simp]
theorem augmentation_app (F : SimplicialDiagram C) (c : C) :
    ((augmentation F).hom).app c =
      diagAugmentation (evalDiagram F c) ≫ colimitEvalComparison F c := rfl

theorem augmentation_naturality {F G : SimplicialDiagram C} (f : F ⟶ G) :
    diagonal.map f ≫ augmentation G = augmentation F ≫ strictColimitMap f := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext c
  apply NatTrans.ext
  funext n
  have h1 := augmentation_app_eq G c n
  have h2 := augmentation_app_eq F c n
  change ((f.app n).hom.app c).app n ≫
      ((diagAugmentation (evalDiagram G c) ≫ colimitEvalComparison G c).app n) =
    ((diagAugmentation (evalDiagram F c) ≫ colimitEvalComparison F c).app n) ≫
      ((strictColimitMap f).hom.app c).app n
  rw [h1, h2]
  exact (congrArg (fun g : F.obj n ⟶ strictColimit G ↦ (g.hom.app c).app n)
    (strictColimitι_comp_map f n)).symm

end Colimits

/-! ### Projective model structures on simplicial diagrams -/

section ModelStructures

variable [HasFiniteProducts C]

private local instance : Reflective (inclusion C) :=
  ⟨reflection, reflectionAdjunction⟩

private local instance : HasLimitsOfSize.{u, u} (Diagram C) :=
  hasLimits_of_reflective (inclusion C)

private local instance : HasColimitsOfSize.{u, u} (Diagram C) :=
  hasColimits_of_reflective (inclusion C)

private local instance (J : Type u) [SmallCategory J] [IsFiltered J] :
    (show ObjectProperty (C ⥤ SSet.{u}) from PreservesFiniteProducts).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le _ := by
    rintro ⟨h⟩
    constructor
    intro k
    let p : ObjectProperty (C ⥤ SSet.{u}) :=
      ObjectProperty.preservesLimitsOfShape (Discrete (Fin k))
    apply p.prop_of_isColimit h.isColimit
    intro j
    exact (h.prop_diag_obj j).preserves k

private local instance (κ : Cardinal.{u}) [Fact κ.IsRegular] :
    (inclusion C).IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    let : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
    infer_instance

private local instance diagramLocallyPresentable : IsLocallyPresentable.{u} (Diagram C) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, (reflectionAdjunction (C := C)).isCardinalLocallyPresentable _⟩

private theorem small_I : IsSmall.{u} (modelCategoryQuillen.I.{u}) := by
  let : Small.{u} ℕ := small_lift.{0, 0, u} _
  unfold modelCategoryQuillen.I
  infer_instance

private theorem small_J : IsSmall.{u} (modelCategoryQuillen.J.{u}) := by
  let : Small.{u} ℕ := small_lift.{0, 0, u} _
  let (n : ℕ) : Small.{u} (Fin (n + 2)) := small_lift.{0, 0, u} _
  unfold modelCategoryQuillen.J
  infer_instance

private def strictGenerators (G : MorphismProperty SSet.{u}) : MorphismProperty (Diagram C) :=
  ofHoms (fun a : C × G.toSet ↦
    reflection.map ((evaluationLeftAdjoint SSet.{u} a.1).map (G.homFamily a.2)))

private theorem small_strictGenerators (G : MorphismProperty SSet.{u}) [IsSmall.{u} G] :
    IsSmall.{u} (strictGenerators (C := C) G) := by
  unfold strictGenerators
  infer_instance

private theorem strictGenerators_rlp_eq (G : MorphismProperty SSet.{u}) :
    (strictGenerators (C := C) G).rlp = (G.rlp.functorCategory C).inverseImage (inclusion C) := by
  rw [← projectiveGenerators_rlp, projectiveGenerators_eq_ofHoms]
  ext X Y p
  constructor
  · intro hp A B i hi
    obtain ⟨⟨j, g⟩⟩ := hi
    exact (reflectionAdjunction.hasLiftingProperty_iff _ p).1
      (hp _ (ofHoms.mk ((j, g) : C × G.toSet)))
  · intro hp A B i hi
    obtain ⟨⟨j, g⟩⟩ := hi
    exact (reflectionAdjunction.hasLiftingProperty_iff _ p).2
      (hp _ (ofHoms.mk ((j, g) : C × G.toSet)))

private theorem kanQuillen_I_rlp :
    modelCategoryQuillen.I.{u}.rlp =
      modelCategoryQuillen.J.{u}.rlp ⊓ simplicialGeometricWeakEquivalences.{u} := by
  let := kanQuillenModelCategory.{u}
  have h1 : modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  rw [h1]
  ext A B f
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff]
  rfl

private theorem strictGenerators_J_rlp :
    letI := modelCategory (C := C)
    (strictGenerators (C := C) modelCategoryQuillen.J).rlp = fibrations (Diagram C) := by
  let := modelCategory (C := C)
  rw [strictGenerators_rlp_eq]
  ext X Y p
  exact (fibrations_iff p).symm

private theorem strictGenerators_I_rlp :
    letI := modelCategory (C := C)
    (strictGenerators (C := C) modelCategoryQuillen.I).rlp = trivialFibrations (Diagram C) := by
  let := modelCategory (C := C)
  rw [strictGenerators_rlp_eq, kanQuillen_I_rlp]
  ext X Y p
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff, fibrations_iff,
    weakEquivalences_iff]
  exact forall_and

/-- The projective model structure on `SmallSimplicialDiagram C`, inherited from
`ProductPreservingDiagramModel.modelCategory`. -/
@[instance_reducible] def projectiveStrictModelCategory :
    ModelCategory (SmallSimplicialDiagram C) :=
  letI := modelCategory (C := C)
  letI := small_I.{u}
  letI := small_J.{u}
  letI := small_strictGenerators (C := C) modelCategoryQuillen.I
  letI := small_strictGenerators (C := C) modelCategoryQuillen.J
  projectiveDiagramModelCategory BisimplicialDiagonal.SmallIndex.{u} (Diagram C)
    (strictGenerators (C := C) modelCategoryQuillen.I)
    (strictGenerators (C := C) modelCategoryQuillen.J)
    (strictGenerators_I_rlp (C := C))
    (strictGenerators_J_rlp (C := C))

theorem projectiveStrictModelCategory_weakEquivalences {F G : SmallSimplicialDiagram C}
    (f : F ⟶ G) :
    letI := projectiveStrictModelCategory (C := C)
    weakEquivalences (SmallSimplicialDiagram C) f ↔
      ∀ m c, simplicialGeometricWeakEquivalences ((f.app m).hom.app c) := by
  let := modelCategory (C := C)
  let := small_I.{u}
  let := small_J.{u}
  let := small_strictGenerators (C := C) modelCategoryQuillen.I
  let := small_strictGenerators (C := C) modelCategoryQuillen.J
  have hcl := (projectiveDiagramModelCategory_classes
    (J := BisimplicialDiagonal.SmallIndex.{u}) (A := Diagram C)
    (strictGenerators (C := C) modelCategoryQuillen.I)
    (strictGenerators (C := C) modelCategoryQuillen.J)
    (strictGenerators_I_rlp (C := C))
    (strictGenerators_J_rlp (C := C))).2.1
  let := projectiveStrictModelCategory (C := C)
  change weakEquivalences (SmallSimplicialDiagram C) f ↔ _
  rw [show weakEquivalences (SmallSimplicialDiagram C) =
      diagramWeakEquivalences BisimplicialDiagonal.SmallIndex.{u} (Diagram C) from hcl]
  change (∀ m, weakEquivalences (Diagram C) (f.app m)) ↔ _
  simp only [weakEquivalences_iff]

theorem projectiveStrictModelCategory_fibrations {F G : SmallSimplicialDiagram C} (f : F ⟶ G) :
    letI := projectiveStrictModelCategory (C := C)
    fibrations (SmallSimplicialDiagram C) f ↔
      ∀ m c, modelCategoryQuillen.J.rlp ((f.app m).hom.app c) := by
  let := modelCategory (C := C)
  let := small_I.{u}
  let := small_J.{u}
  let := small_strictGenerators (C := C) modelCategoryQuillen.I
  let := small_strictGenerators (C := C) modelCategoryQuillen.J
  have hcl := (projectiveDiagramModelCategory_classes
    (J := BisimplicialDiagonal.SmallIndex.{u}) (A := Diagram C)
    (strictGenerators (C := C) modelCategoryQuillen.I)
    (strictGenerators (C := C) modelCategoryQuillen.J)
    (strictGenerators_I_rlp (C := C))
    (strictGenerators_J_rlp (C := C))).1
  let := projectiveStrictModelCategory (C := C)
  change fibrations (SmallSimplicialDiagram C) f ↔ _
  rw [show fibrations (SmallSimplicialDiagram C) =
      projectiveFibrations BisimplicialDiagonal.SmallIndex.{u} (Diagram C) from hcl]
  change (∀ m, fibrations (Diagram C) (f.app m)) ↔ _
  simp only [fibrations_iff]

private theorem projectiveStrictModelCategory_trivialFibrations {F G : SmallSimplicialDiagram C}
    (f : F ⟶ G) :
    letI := projectiveStrictModelCategory (C := C)
    trivialFibrations (SmallSimplicialDiagram C) f ↔
      ∀ m c, trivialKanFibrations ((f.app m).hom.app c) := by
  let := projectiveStrictModelCategory (C := C)
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
    projectiveStrictModelCategory_fibrations, projectiveStrictModelCategory_weakEquivalences,
    ← forall_and]
  refine forall_congr' fun m ↦ ?_
  rw [← forall_and]
  refine forall_congr' fun c ↦ ?_
  let := kanQuillenModelCategory.{u}
  have h := mem_trivialFibrations_iff ((f.app m).hom.app c)
  rw [fibration_iff, weakEquivalence_iff] at h
  have htk : trivialFibrations SSet.{u} ((f.app m).hom.app c) ↔
      trivialKanFibrations ((f.app m).hom.app c) := by
    rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
  exact h.symm.trans htk

/-! ### Ambient projective model structure on `SmallIndex.{u} ⥤ (C ⥤ SSet.{u})` -/

private abbrev SmallAmbientDiagram (C : Type u) [SmallCategory C] :=
  BisimplicialDiagonal.SmallIndex.{u} ⥤ (C ⥤ SSet.{u})

private abbrev reindexAmbient :
    (SimplexCategoryᵒᵖ ⥤ (C ⥤ SSet.{u})) ≌ SmallAmbientDiagram C :=
  (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft

private local instance : IsLocallyPresentable.{u} (C ⥤ SSet.{u}) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  infer_instance

omit [HasFiniteProducts C] in
private theorem projectiveGenerators_J_rlp :
    letI := projectiveKanQuillenModelCategory C
    (projectiveGenerators C modelCategoryQuillen.J).rlp = fibrations (C ⥤ SSet.{u}) := by
  let := projectiveKanQuillenModelCategory C
  rw [projectiveGenerators_rlp]
  exact (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C).symm

omit [HasFiniteProducts C] in
private theorem projectiveGenerators_I_rlp :
    letI := projectiveKanQuillenModelCategory C
    (projectiveGenerators C modelCategoryQuillen.I).rlp = trivialFibrations (C ⥤ SSet.{u}) := by
  let := projectiveKanQuillenModelCategory C
  rw [projectiveGenerators_rlp, kanQuillen_I_rlp]
  ext X Y p
  rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
    projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
    projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  exact forall_and

@[instance_reducible]
private def projectiveAmbientModelCategory : ModelCategory (SmallAmbientDiagram C) :=
  letI := projectiveKanQuillenModelCategory C
  letI := small_I.{u}
  letI := small_J.{u}
  projectiveDiagramModelCategory BisimplicialDiagonal.SmallIndex.{u} (C ⥤ SSet.{u})
    (projectiveGenerators C modelCategoryQuillen.I)
    (projectiveGenerators C modelCategoryQuillen.J)
    (projectiveGenerators_I_rlp (C := C))
    (projectiveGenerators_J_rlp (C := C))

omit [HasFiniteProducts C] in
private theorem projectiveAmbient_weakEquivalences {F G : SmallAmbientDiagram C} (f : F ⟶ G) :
    letI := projectiveAmbientModelCategory (C := C)
    weakEquivalences (SmallAmbientDiagram C) f ↔
      ∀ m c, simplicialGeometricWeakEquivalences ((f.app m).app c) := by
  let := projectiveKanQuillenModelCategory C
  let := small_I.{u}
  let := small_J.{u}
  have hcl := (projectiveDiagramModelCategory_classes
    (J := BisimplicialDiagonal.SmallIndex.{u}) (A := C ⥤ SSet.{u})
    (projectiveGenerators C modelCategoryQuillen.I)
    (projectiveGenerators C modelCategoryQuillen.J)
    (projectiveGenerators_I_rlp (C := C))
    (projectiveGenerators_J_rlp (C := C))).2.1
  let := projectiveAmbientModelCategory (C := C)
  change weakEquivalences (SmallAmbientDiagram C) f ↔ _
  rw [show weakEquivalences (SmallAmbientDiagram C) =
      diagramWeakEquivalences BisimplicialDiagonal.SmallIndex.{u} (C ⥤ SSet.{u}) from hcl]
  change (∀ m, weakEquivalences (C ⥤ SSet.{u}) (f.app m)) ↔ _
  simp only [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
  rfl

omit [HasFiniteProducts C] in
private theorem projectiveAmbient_fibrations {F G : SmallAmbientDiagram C} (f : F ⟶ G) :
    letI := projectiveAmbientModelCategory (C := C)
    fibrations (SmallAmbientDiagram C) f ↔
      ∀ m c, modelCategoryQuillen.J.rlp ((f.app m).app c) := by
  let := projectiveKanQuillenModelCategory C
  let := small_I.{u}
  let := small_J.{u}
  have hcl := (projectiveDiagramModelCategory_classes
    (J := BisimplicialDiagonal.SmallIndex.{u}) (A := C ⥤ SSet.{u})
    (projectiveGenerators C modelCategoryQuillen.I)
    (projectiveGenerators C modelCategoryQuillen.J)
    (projectiveGenerators_I_rlp (C := C))
    (projectiveGenerators_J_rlp (C := C))).1
  let := projectiveAmbientModelCategory (C := C)
  change fibrations (SmallAmbientDiagram C) f ↔ _
  rw [show fibrations (SmallAmbientDiagram C) =
      projectiveFibrations BisimplicialDiagonal.SmallIndex.{u} (C ⥤ SSet.{u}) from hcl]
  change (∀ m, fibrations (C ⥤ SSet.{u}) (f.app m)) ↔ _
  simp only [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  rfl

private theorem isQuillen_of_right_generic {A B : Type*} [Category A] [Category B]
    [ModelCategory A] [ModelCategory B]
    {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    (hf : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), fibrations B p → fibrations A (R.map p))
    (ht : ∀ ⦃X Y : B⦄ (p : X ⟶ Y), trivialFibrations B p → trivialFibrations A (R.map p)) :
    IsQuillenAdjunction adj where
  map_cofibration := by
    intro U V i hi
    rw [← trivialFibrations_llp] at hi ⊢
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2 (hi _ (ht p hp))
  map_trivialCofibration := by
    intro U V i hi
    rw [← fibrations_llp] at hi ⊢
    intro X Y p hp
    exact (adj.hasLiftingProperty_iff i p).2 (hi _ (hf p hp))

/-- Cofibrant objects are closed under isomorphism. -/
private theorem isCofibrant_of_iso {A : Type*} [Category A] [ModelCategory A]
    {X Y : A} (e : X ≅ Y) [IsCofibrant X] : IsCofibrant Y := by
  rw [isCofibrant_iff]
  have hEq : initial.to Y = initial.to X ≫ e.hom := initial.hom_ext _ _
  rw [hEq]
  exact (cofibration_iff _).2 ((cofibrations A).comp_mem _ _
    ((cofibration_iff _).1 ((isCofibrant_iff X).1 inferInstance))
    (MorphismProperty.isomorphisms_le_of_containsIdentities (cofibrations A) _ inferInstance))

/-- Left Quillen functors preserve cofibrant objects. -/
private theorem isCofibrant_leftAdjoint_of_isQuillen {A B : Type*} [Category A] [Category B]
    [ModelCategory A] [ModelCategory B]
    {L : A ⥤ B} {R : B ⥤ A} {adj : L ⊣ R} (h : IsQuillenAdjunction adj)
    (X : A) [IsCofibrant X] : IsCofibrant (L.obj X) := by
  have : L.IsLeftAdjoint := adj.isLeftAdjoint
  let e : ⊥_ B ≅ L.obj (⊥_ A) :=
    (initialIsInitial.isInitialObj L).uniqueUpToIso initialIsInitial |>.symm
  have hEq : initial.to (L.obj X) = e.hom ≫ L.map (initial.to X) := initial.hom_ext _ _
  rw [isCofibrant_iff, hEq]
  have h1 : Cofibration (L.map (initial.to X)) :=
    (cofibration_iff _).2 (h.map_cofibration _ ((cofibration_iff _).1 ((isCofibrant_iff X).1 inferInstance)))
  exact (cofibration_iff _).2 ((cofibrations B).comp_mem _ _
    (MorphismProperty.isomorphisms_le_of_containsIdentities _ _ inferInstance)
    ((cofibration_iff _).1 h1))

/-! ### Quillen adjunctions: reflection, colimits, and evaluation -/

private def reflectionWhiskerAdjunction :
    ((Functor.whiskeringRight BisimplicialDiagonal.SmallIndex.{u} _ _).obj
      (reflection (C := C))) ⊣
    ((Functor.whiskeringRight BisimplicialDiagonal.SmallIndex.{u} _ _).obj (inclusion C)) :=
  (reflectionAdjunction (C := C)).whiskerRight BisimplicialDiagonal.SmallIndex.{u}

private theorem reflectionWhisker_isQuillen :
    letI := projectiveAmbientModelCategory (C := C)
    letI := projectiveStrictModelCategory (C := C)
    IsQuillenAdjunction (reflectionWhiskerAdjunction (C := C)) := by
  let := projectiveAmbientModelCategory (C := C)
  let := projectiveStrictModelCategory (C := C)
  refine isQuillen_of_right_generic (reflectionWhiskerAdjunction (C := C)) ?_ ?_
  · intro X Y p hp
    rw [projectiveStrictModelCategory_fibrations] at hp
    rw [projectiveAmbient_fibrations]
    exact hp
  · intro X Y p hp
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff] at hp
    rw [projectiveStrictModelCategory_fibrations] at hp
    rw [projectiveStrictModelCategory_weakEquivalences] at hp
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
      projectiveAmbient_fibrations, projectiveAmbient_weakEquivalences]
    exact hp

omit [HasFiniteProducts C] in
private theorem colimAmbient_isQuillen :
    letI := projectiveAmbientModelCategory (C := C)
    letI := projectiveKanQuillenModelCategory C
    IsQuillenAdjunction
      (colimConstAdj : (colim : SmallAmbientDiagram C ⥤ (C ⥤ SSet.{u})) ⊣
        Functor.const BisimplicialDiagonal.SmallIndex.{u}) := by
  let := projectiveAmbientModelCategory (C := C)
  let := projectiveKanQuillenModelCategory C
  refine isQuillen_of_right_generic colimConstAdj ?_ ?_
  · intro X Y p hp
    rw [projectiveAmbient_fibrations]
    intro _
    exact (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C ▸ hp :
      modelCategoryQuillen.J.rlp.functorCategory C p)
  · intro X Y p hp
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff] at hp ⊢
    rw [projectiveAmbient_fibrations, projectiveAmbient_weakEquivalences]
    exact ⟨fun _ ↦ (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C ▸ hp.1 :
        modelCategoryQuillen.J.rlp.functorCategory C p),
      fun _ ↦ (projectiveKanQuillenModelCategory_geometricWeakEquivalences C ▸ hp.2 :
        simplicialGeometricWeakEquivalences.functorCategory C p)⟩

private theorem colimStrict_isQuillen :
    letI := projectiveStrictModelCategory (C := C)
    letI := modelCategory (C := C)
    IsQuillenAdjunction
      (colimConstAdj : (colim : SmallSimplicialDiagram C ⥤ Diagram C) ⊣
        Functor.const BisimplicialDiagonal.SmallIndex.{u}) := by
  let := projectiveStrictModelCategory (C := C)
  let := modelCategory (C := C)
  refine isQuillen_of_right_generic colimConstAdj ?_ ?_
  · intro X Y p hp
    rw [projectiveStrictModelCategory_fibrations]
    intro _
    exact (fibrations_iff p).1 hp
  · intro X Y p hp
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff] at hp ⊢
    rw [projectiveStrictModelCategory_fibrations, projectiveStrictModelCategory_weakEquivalences]
    exact ⟨fun _ ↦ (fibrations_iff p).1 hp.1, fun _ ↦ (weakEquivalences_iff p).1 hp.2⟩

/-- Right adjoint to evaluation at `j : J` on `J ⥤ A`, sending `Y` to `k ↦ ∏_{k ⟶ j} Y`. -/
private def evalRightAdjoint {J : Type u} [SmallCategory J] {A : Type*} [Category A]
    [HasProducts.{u} A] (j : J) : A ⥤ (J ⥤ A) where
  obj Y :=
    { obj k := ∏ᶜ fun (_ : k ⟶ j) ↦ Y
      map {k₁ k₂} f := Limits.Pi.lift fun β ↦ Limits.Pi.π (fun _ : k₁ ⟶ j ↦ Y) (f ≫ β)
      map_id k := by
        apply Limits.Pi.hom_ext
        intro β
        rw [Limits.Pi.lift_comp_π, Category.id_comp, Category.id_comp]
      map_comp f g := by
        apply Limits.Pi.hom_ext
        intro γ
        rw [Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
          Category.assoc] }
  map {Y₁ Y₂} p :=
    { app k := Limits.Pi.map fun (_ : k ⟶ j) ↦ p
      naturality {k₁ k₂} f := by
        apply Limits.Pi.hom_ext
        intro β
        rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π,
          Limits.Pi.lift_comp_π_assoc, Limits.Pi.map_π] }
  map_id Y := by
    apply NatTrans.ext
    funext k
    apply Limits.Pi.hom_ext
    intro β
    simp
  map_comp p q := by
    apply NatTrans.ext
    funext k
    apply Limits.Pi.hom_ext
    intro β
    simp

set_option backward.isDefEq.respectTransparency false in
private def evalRightAdjunction {J : Type u} [SmallCategory J] {A : Type*} [Category A]
    [HasProducts.{u} A] (j : J) :
    (CategoryTheory.evaluation J A).obj j ⊣ evalRightAdjoint (J := J) (A := A) j :=
  Adjunction.mkOfHomEquiv
    { homEquiv F Y :=
        { toFun φ :=
            { app k := Limits.Pi.lift fun α : k ⟶ j ↦ F.map α ≫ φ
              naturality {k₁ k₂} f := by
                apply Limits.Pi.hom_ext
                intro β
                dsimp only [evalRightAdjoint]
                rw [Category.assoc, Category.assoc, Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π,
                  Limits.Pi.lift_comp_π, F.map_comp, Category.assoc] }
          invFun η := η.app j ≫ Limits.Pi.π (fun _ : j ⟶ j ↦ Y) (𝟙 j)
          left_inv φ := by
            change Limits.Pi.lift (fun α : j ⟶ j ↦ F.map α ≫ φ) ≫ Limits.Pi.π _ (𝟙 j) = φ
            rw [Limits.Pi.lift_comp_π, F.map_id, Category.id_comp]
          right_inv η := by
            apply NatTrans.ext
            funext k
            apply Limits.Pi.hom_ext
            intro α
            dsimp only
            rw [Limits.Pi.lift_comp_π, ← Category.assoc, η.naturality α, Category.assoc]
            change η.app k ≫ (Limits.Pi.lift fun β : j ⟶ j ↦
              Limits.Pi.π (fun _ : k ⟶ j ↦ Y) (α ≫ β)) ≫ Limits.Pi.π _ (𝟙 j) =
              η.app k ≫ Limits.Pi.π _ α
            rw [Limits.Pi.lift_comp_π, Category.comp_id] }
      homEquiv_naturality_left_symm := by
        intro F F' Y f η
        change (f.app j ≫ η.app j) ≫ Limits.Pi.π _ (𝟙 j) =
          f.app j ≫ η.app j ≫ Limits.Pi.π _ (𝟙 j)
        exact Category.assoc _ _ _
      homEquiv_naturality_right := by
        intro F Y Y' φ g
        apply NatTrans.ext
        funext k
        apply Limits.Pi.hom_ext
        intro α
        change Limits.Pi.lift (fun β : k ⟶ j ↦ F.map β ≫ φ ≫ g) ≫ Limits.Pi.π _ α =
          (Limits.Pi.lift (fun β : k ⟶ j ↦ F.map β ≫ φ) ≫ Limits.Pi.map fun _ ↦ g) ≫
            Limits.Pi.π _ α
        rw [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc,
          Category.assoc] }

private theorem pi_map_mem_rlp {A : Type*} [Category A] {P : MorphismProperty A}
    {I : Type*} {X Y : I → A} [HasProduct X] [HasProduct Y]
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, P.rlp (f i)) :
    P.rlp (Limits.Pi.map f) := by
  intro U V g hg
  refine ⟨fun {t b} sq ↦ ⟨⟨?_⟩⟩⟩
  have hsq_i (i : I) : CommSq (t ≫ Limits.Pi.π X i) g (f i) (b ≫ Limits.Pi.π Y i) :=
    ⟨by rw [Category.assoc, ← Limits.Pi.map_π, ← Category.assoc, sq.w, Category.assoc]⟩
  refine
    { l := Limits.Pi.lift fun i ↦ ((hf i g hg).sq_hasLift (hsq_i i)).exists_lift.some.l
      fac_left := by
        apply Limits.Pi.hom_ext
        intro i
        rw [Category.assoc, Limits.Pi.lift_comp_π]
        exact ((hf i g hg).sq_hasLift (hsq_i i)).exists_lift.some.fac_left
      fac_right := by
        apply Limits.Pi.hom_ext
        intro i
        rw [Category.assoc, Limits.Pi.map_π, Limits.Pi.lift_comp_π_assoc]
        exact ((hf i g hg).sq_hasLift (hsq_i i)).exists_lift.some.fac_right }

omit [HasFiniteProducts C] in
private theorem evalAtDegreeAmbient_isCofibrant (Q : SmallAmbientDiagram C)
    (hQ : letI := projectiveAmbientModelCategory (C := C); IsCofibrant Q)
    (m : BisimplicialDiagonal.SmallIndex.{u}) :
    letI := projectiveKanQuillenModelCategory C
    IsCofibrant (Q.obj m) := by
  let := projectiveAmbientModelCategory (C := C)
  let := projectiveKanQuillenModelCategory C
  have hQ' : IsQuillenAdjunction
      (evalRightAdjunction (J := BisimplicialDiagonal.SmallIndex.{u}) (A := C ⥤ SSet.{u}) m) := by
    refine isQuillen_of_right_generic _ ?_ ?_
    · intro X Y p hp
      rw [projectiveAmbient_fibrations]
      intro k c
      have hpc : modelCategoryQuillen.J.rlp (p.app c) :=
        (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C ▸ hp :
          modelCategoryQuillen.J.rlp.functorCategory C p) c
      let eX : (∏ᶜ fun (_ : k ⟶ m) ↦ X).obj c ≅ ∏ᶜ fun (_ : k ⟶ m) ↦ X.obj c :=
        asIso (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
          (fun (_ : k ⟶ m) ↦ X))
      let eY : (∏ᶜ fun (_ : k ⟶ m) ↦ Y).obj c ≅ ∏ᶜ fun (_ : k ⟶ m) ↦ Y.obj c :=
        asIso (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
          (fun (_ : k ⟶ m) ↦ Y))
      have hcomm : ((Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c) ≫ eY.hom =
          eX.hom ≫ Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c := by
        apply Limits.Pi.hom_ext
        intro α
        rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
        change (Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c ≫
            (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
              (fun (_ : k ⟶ m) ↦ Y) ≫ Limits.Pi.π _ α) =
          (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
            (fun (_ : k ⟶ m) ↦ X) ≫ Limits.Pi.π _ α) ≫ p.app c
        rw [Limits.piComparison_comp_π, Limits.piComparison_comp_π]
        exact NatTrans.congr_app (Limits.Pi.map_π (fun (_ : k ⟶ m) ↦ p) α) c
      have hpi : modelCategoryQuillen.J.rlp (Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c) :=
        pi_map_mem_rlp _ fun _ ↦ hpc
      have hXiso : modelCategoryQuillen.J.rlp eX.hom :=
        MorphismProperty.isomorphisms_le_of_containsIdentities _ _ (show IsIso eX.hom from inferInstance)
      have hYiso : modelCategoryQuillen.J.rlp eY.inv :=
        MorphismProperty.isomorphisms_le_of_containsIdentities _ _ (show IsIso eY.inv from inferInstance)
      have h := modelCategoryQuillen.J.rlp.comp_mem _ _ hXiso
        (modelCategoryQuillen.J.rlp.comp_mem _ _ hpi hYiso)
      have heq : (Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c =
          eX.hom ≫ (Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c) ≫ eY.inv := by
        rw [← Category.assoc, ← hcomm, Category.assoc, eY.hom_inv_id, Category.comp_id]
      exact heq.symm ▸ h
    · intro X Y p hp
      rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff] at hp ⊢
      have htf : ∀ c, trivialKanFibrations (p.app c) := by
        intro c
        let := kanQuillenModelCategory.{u}
        have h1 : fibrations SSet.{u} (p.app c) :=
          (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp C ▸ hp.1 :
            modelCategoryQuillen.J.rlp.functorCategory C p) c
        have h2 : weakEquivalences SSet.{u} (p.app c) :=
          (projectiveKanQuillenModelCategory_geometricWeakEquivalences C ▸ hp.2 :
            simplicialGeometricWeakEquivalences.functorCategory C p) c
        have h3 : trivialFibrations SSet.{u} (p.app c) :=
          (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 h1, (weakEquivalence_iff _).2 h2⟩
        rwa [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at h3
      have htf' : ∀ k c, trivialKanFibrations ((Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c) := by
        intro k c
        let eX : (∏ᶜ fun (_ : k ⟶ m) ↦ X).obj c ≅ ∏ᶜ fun (_ : k ⟶ m) ↦ X.obj c :=
          asIso (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
            (fun (_ : k ⟶ m) ↦ X))
        let eY : (∏ᶜ fun (_ : k ⟶ m) ↦ Y).obj c ≅ ∏ᶜ fun (_ : k ⟶ m) ↦ Y.obj c :=
          asIso (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
            (fun (_ : k ⟶ m) ↦ Y))
        have hcomm : ((Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c) ≫ eY.hom =
            eX.hom ≫ Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c := by
          apply Limits.Pi.hom_ext
          intro α
          rw [Category.assoc, Category.assoc, Limits.Pi.map_π]
          change (Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c ≫
              (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
                (fun (_ : k ⟶ m) ↦ Y) ≫ Limits.Pi.π _ α) =
            (Limits.piComparison ((CategoryTheory.evaluation C SSet.{u}).obj c)
              (fun (_ : k ⟶ m) ↦ X) ≫ Limits.Pi.π _ α) ≫ p.app c
          rw [Limits.piComparison_comp_π, Limits.piComparison_comp_π]
          exact NatTrans.congr_app (Limits.Pi.map_π (fun (_ : k ⟶ m) ↦ p) α) c
        have hpi : trivialKanFibrations (Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c) := by
          let := kanQuillenModelCategory.{u}
          have htk_iff {U V : SSet.{u}} (f : U ⟶ V) :
              trivialKanFibrations f ↔ (monomorphisms SSet.{u}).rlp f := by
            rw [SSet.rlp_monomorphisms]
          exact (htk_iff _).2 (pi_map_mem_rlp _ fun _ ↦ (htk_iff _).1 (htf c))
        have hXiso : trivialKanFibrations eX.hom :=
          MorphismProperty.isomorphisms_le_of_containsIdentities _ _ (show IsIso eX.hom from inferInstance)
        have hYiso : trivialKanFibrations eY.inv :=
          MorphismProperty.isomorphisms_le_of_containsIdentities _ _ (show IsIso eY.inv from inferInstance)
        have h := trivialKanFibrations.comp_mem _ _ hXiso
          (trivialKanFibrations.comp_mem _ _ hpi hYiso)
        have heq : (Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c =
            eX.hom ≫ (Limits.Pi.map fun (_ : k ⟶ m) ↦ p.app c) ≫ eY.inv := by
          rw [← Category.assoc, ← hcomm, Category.assoc, eY.hom_inv_id, Category.comp_id]
        exact heq.symm ▸ h
      rw [projectiveAmbient_fibrations, projectiveAmbient_weakEquivalences]
      refine ⟨fun k c ↦ ?_, fun k c ↦ ?_⟩
      · let := kanQuillenModelCategory.{u}
        have h3 : trivialFibrations SSet.{u} ((Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c) := by
          rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
          exact htf' k c
        exact (fibration_iff _).1 ((mem_trivialFibrations_iff _).1 h3).1
      · let := kanQuillenModelCategory.{u}
        have h3 : trivialFibrations SSet.{u} ((Limits.Pi.map fun (_ : k ⟶ m) ↦ p).app c) := by
          rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
          exact htf' k c
        exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 h3).2
  exact isCofibrant_leftAdjoint_of_isQuillen hQ' Q

omit [HasFiniteProducts C] in
private theorem evalAtObjAmbient_isCofibrant (Q : SmallAmbientDiagram C)
    (hQ : letI := projectiveAmbientModelCategory (C := C); IsCofibrant Q) (c : C) :
    letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u}
    IsCofibrant (Q ⋙ (CategoryTheory.evaluation C SSet.{u}).obj c) := by
  let := projectiveAmbientModelCategory (C := C)
  let := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u}
  have hQ' : IsQuillenAdjunction
      ((evalRightAdjunction (J := C) (A := SSet.{u}) c).whiskerRight
        BisimplicialDiagonal.SmallIndex.{u}) := by
    refine isQuillen_of_right_generic _ ?_ ?_
    · intro X Y p hp
      rw [projectiveAmbient_fibrations]
      intro m d
      have hpm : modelCategoryQuillen.J.rlp (p.app m) :=
        (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp
          BisimplicialDiagonal.SmallIndex.{u} ▸ hp :
          modelCategoryQuillen.J.rlp.functorCategory BisimplicialDiagonal.SmallIndex.{u} p) m
      exact pi_map_mem_rlp _ fun _ ↦ hpm
    · intro X Y p hp
      rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff] at hp ⊢
      have htf : ∀ m, trivialKanFibrations (p.app m) := by
        intro m
        let := kanQuillenModelCategory.{u}
        have h1 : fibrations SSet.{u} (p.app m) :=
          (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp
            BisimplicialDiagonal.SmallIndex.{u} ▸ hp.1 :
            modelCategoryQuillen.J.rlp.functorCategory BisimplicialDiagonal.SmallIndex.{u} p) m
        have h2 : weakEquivalences SSet.{u} (p.app m) :=
          (projectiveKanQuillenModelCategory_geometricWeakEquivalences
            BisimplicialDiagonal.SmallIndex.{u} ▸ hp.2 :
            simplicialGeometricWeakEquivalences.functorCategory
              BisimplicialDiagonal.SmallIndex.{u} p) m
        have h3 : trivialFibrations SSet.{u} (p.app m) :=
          (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 h1, (weakEquivalence_iff _).2 h2⟩
        rwa [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms] at h3
      rw [projectiveAmbient_fibrations, projectiveAmbient_weakEquivalences]
      refine ⟨fun m d ↦ pi_map_mem_rlp _ fun _ ↦
        (projectiveKanQuillenModelCategory_fibrations_eq_hornRlp
          BisimplicialDiagonal.SmallIndex.{u} ▸ hp.1 :
          modelCategoryQuillen.J.rlp.functorCategory BisimplicialDiagonal.SmallIndex.{u} p) m,
        fun m d ↦ ?_⟩
      let := kanQuillenModelCategory.{u}
      have hpi : trivialKanFibrations (Limits.Pi.map fun (_ : d ⟶ c) ↦ p.app m) := by
        have htk_iff {U V : SSet.{u}} (f : U ⟶ V) :
            trivialKanFibrations f ↔ (monomorphisms SSet.{u}).rlp f := by
          rw [SSet.rlp_monomorphisms]
        exact (htk_iff _).2 (pi_map_mem_rlp _ fun _ ↦ (htk_iff _).1 (htf m))
      have h3 : trivialFibrations SSet.{u} (Limits.Pi.map fun (_ : d ⟶ c) ↦ p.app m) := by
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
        exact hpi
      exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 h3).2
  exact isCofibrant_leftAdjoint_of_isQuillen hQ' Q

/-! ### Diagonal and augmentation weak equivalences -/

/-- Any degreewise geometric weak equivalence of bisimplicial sets induces a geometric weak
equivalence on diagonals (via `DuggerBisimplicialDiagonal`). -/
private theorem bisimplicialDiagonal_weakEquivalence {X Y : BisimplicialDiagonal.Diagram.{u}}
    (f : X ⟶ Y) (hf : ∀ m, simplicialGeometricWeakEquivalences (f.app m)) :
    simplicialGeometricWeakEquivalences (BisimplicialDiagonal.diagonal.map f) := by
  let := kanQuillenModelCategory.{u}
  exact (weakEquivalence_iff _).1
    (WeakExponentialLimit.Dugger.bisimplicialDiagonal_map_weakEquivalence f
      fun m ↦ (weakEquivalence_iff _).2 (hf m))

/-- Any degreewise weak equivalence of simplicial objects of `Diagram C` induces a weak
equivalence on pointwise diagonals. -/
theorem diagonal_map_weakEquivalence {F G : SimplicialDiagram C} (f : F ⟶ G)
    (hf : ∀ m c, simplicialGeometricWeakEquivalences ((f.app m).hom.app c)) :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) (diagonal.map f) := by
  let := modelCategory (C := C)
  rw [weakEquivalences_iff]
  intro c
  exact bisimplicialDiagonal_weakEquivalence (evalDiagramMap f c) fun m ↦ hf m c

private theorem bisimplicialAugmentation_weak_of_isCofibrant (Q : BisimplicialDiagonal.Diagram.{u})
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    simplicialGeometricWeakEquivalences (diagAugmentation Q) := by
  let := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u}
  let reidx : BisimplicialDiagonal.Diagram.{u} ≌ BisimplicialDiagonal.SmallDiagram.{u} :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft
  let R := BisimplicialDiagonal.projectiveResolution Q
  let p : R ⟶ Q := BisimplicialDiagonal.projectiveResolutionTo Q
  have hp : trivialFibrations BisimplicialDiagonal.SmallDiagram.{u} (reidx.functor.map p) := by
    rw [mem_trivialFibrations_iff, fibration_iff, weakEquivalence_iff,
      projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
    · let := kanQuillenModelCategory.{u}
      have htk := BisimplicialDiagonal.projectiveResolutionTo_trivialKanFibration Q (AsSmall.down.obj n)
      have h3 : trivialFibrations SSet.{u} (p.app (AsSmall.down.obj n)) := by
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
        exact htk
      exact (fibration_iff _).1 ((mem_trivialFibrations_iff _).1 h3).1
    · let := kanQuillenModelCategory.{u}
      have htk := BisimplicialDiagonal.projectiveResolutionTo_trivialKanFibration Q (AsSmall.down.obj n)
      have h3 : trivialFibrations SSet.{u} (p.app (AsSmall.down.obj n)) := by
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
        exact htk
      exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 h3).2
  have hlift : HasLiftingProperty (initial.to (reidx.functor.obj Q)) (reidx.functor.map p) :=
    (cofibrations_rlp (C := BisimplicialDiagonal.SmallDiagram.{u}) ▸ hp) _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hQ))
  have hsq : CommSq (initial.to (reidx.functor.obj R)) (initial.to (reidx.functor.obj Q))
      (reidx.functor.map p) (𝟙 (reidx.functor.obj Q)) := ⟨by apply initial.hom_ext⟩
  obtain ⟨sqLift⟩ := (hlift.sq_hasLift hsq).exists_lift
  let s : Q ⟶ R := reidx.functor.preimage sqLift.l
  have hsp : s ≫ p = 𝟙 Q := by
    apply reidx.functor.map_injective
    rw [reidx.functor.map_comp, reidx.functor.map_id, Functor.map_preimage]
    exact sqLift.fac_right
  have hR : simplicialGeometricWeakEquivalences (diagAugmentation R) := by
    have h1 := BisimplicialDiagonal.realizationToColimit_projectiveResolution_weak Q
    rw [← realizationIso_comp_diagAugmentation R] at h1
    let := kanQuillenModelCategory.{u}
    exact (weakEquivalences SSet.{u}).of_precomp (BisimplicialDiagonal.realizationIso R).hom
      (diagAugmentation R)
      (MorphismProperty.isomorphisms_le_of_containsIdentities (weakEquivalences SSet.{u}) _ inferInstance)
      h1
  let := kanQuillenModelCategory.{u}
  have hret : RetractArrow (diagAugmentation Q) (diagAugmentation R) :=
    { i := Arrow.homMk (BisimplicialDiagonal.diagonal.map s) (Limits.colimMap s)
        (diagAugmentation_naturality s)
      r := Arrow.homMk (BisimplicialDiagonal.diagonal.map p) (Limits.colimMap p)
        (diagAugmentation_naturality p)
      retract := by
        apply Arrow.hom_ext
        · change BisimplicialDiagonal.diagonal.map s ≫ BisimplicialDiagonal.diagonal.map p = 𝟙 _
          rw [← BisimplicialDiagonal.diagonal.map_comp, hsp, BisimplicialDiagonal.diagonal.map_id]
        · change Limits.colimMap s ≫ Limits.colimMap p = 𝟙 _
          apply colimit.hom_ext
          intro n
          rw [Limits.ι_colimMap_assoc, Limits.ι_colimMap, ← Category.assoc, ← NatTrans.comp_app,
            hsp, NatTrans.id_app, Category.id_comp, Category.comp_id] }
  exact (weakEquivalences SSet.{u}).of_retract hret hR

/-- Core step: for any simplicial object `F` in `Diagram C`, reflecting an ambient projective
resolution `q : Q ⟶ F ⋙ inclusion C` yields a projectively cofibrant replacement `p₀ : P₀ ⟶ F`
whose augmentation `augmentation P₀ : diagonal.obj P₀ ⟶ strictColimit P₀` is a weak equivalence
in `Diagram C`. -/
private theorem exists_reflected_resolution_augmentation_weak (F : SimplicialDiagram C) :
    letI := projectiveStrictModelCategory (C := C)
    letI := modelCategory (C := C)
    ∃ (P₀ : SimplicialDiagram C) (p₀ : P₀ ⟶ F),
      IsCofibrant (reindexStrict.functor.obj P₀) ∧
      weakEquivalences (SmallSimplicialDiagram C) (reindexStrict.functor.map p₀) ∧
      weakEquivalences (Diagram C) (augmentation P₀) := by
  let amb := projectiveAmbientModelCategory (C := C)
  let str := projectiveStrictModelCategory (C := C)
  let := modelCategory (C := C)
  let Famb : SmallAmbientDiagram C := reindexAmbient.functor.obj (F ⋙ inclusion C)
  let Qsmall : SmallAmbientDiagram C :=
    @CofibrantObject.HoCat.resolutionObj _ _ amb Famb
  let qsmall : Qsmall ⟶ Famb :=
    @CofibrantObject.HoCat.pResolutionObj _ _ amb Famb
  have hQsmall_cof : letI := amb; IsCofibrant Qsmall := by
    let := amb
    infer_instance
  have hqsmall_we : ∀ m c, simplicialGeometricWeakEquivalences ((qsmall.app m).app c) := by
    let := amb
    have hwe : WeakEquivalence qsmall := inferInstance
    exact (projectiveAmbient_weakEquivalences qsmall).1 ((weakEquivalence_iff qsmall).1 hwe)
  let Q : SimplexCategoryᵒᵖ ⥤ (C ⥤ SSet.{u}) := reindexAmbient.inverse.obj Qsmall
  let q : Q ⟶ F ⋙ inclusion C :=
    reindexAmbient.inverse.map qsmall ≫ reindexAmbient.unitIso.inv.app (F ⋙ inclusion C)
  have hq_we : ∀ (n : SimplexCategoryᵒᵖ) (c : C),
      simplicialGeometricWeakEquivalences ((q.app n).app c) := by
    intro n c
    let := kanQuillenModelCategory.{u}
    have hi : IsIso (((reindexAmbient.unitIso.inv.app (F ⋙ inclusion C)).app n).app c) :=
      (((CategoryTheory.evaluation C SSet.{u}).obj c).mapIso
        (((CategoryTheory.evaluation SimplexCategoryᵒᵖ (C ⥤ SSet.{u})).obj n).mapIso
          (reindexAmbient.unitIso.app (F ⋙ inclusion C)).symm)).isIso_hom
    change simplicialGeometricWeakEquivalences
      ((qsmall.app (AsSmall.up.obj n)).app c ≫
        ((reindexAmbient.unitIso.inv.app (F ⋙ inclusion C)).app n).app c)
    exact (weakEquivalences SSet.{u}).comp_mem _ _ (hqsmall_we (AsSmall.up.obj n) c)
      (MorphismProperty.isomorphisms_le_of_containsIdentities (weakEquivalences SSet.{u}) _ hi)
  let P₀ : SimplicialDiagram C := Q ⋙ reflection
  let p₀ : P₀ ⟶ F :=
    { app n := ((reflectionAdjunction (C := C)).homEquiv (Q.obj n) (F.obj n)).symm (q.app n)
      naturality {m n} a := by
        apply ((reflectionAdjunction (C := C)).homEquiv (Q.obj m) (F.obj n)).injective
        change ((reflectionAdjunction (C := C)).homEquiv (Q.obj m) (F.obj n))
            (reflection.map (Q.map a) ≫
              ((reflectionAdjunction (C := C)).homEquiv (Q.obj n) (F.obj n)).symm (q.app n)) =
          ((reflectionAdjunction (C := C)).homEquiv (Q.obj m) (F.obj n))
            (((reflectionAdjunction (C := C)).homEquiv (Q.obj m) (F.obj m)).symm (q.app m) ≫
              F.map a)
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
          Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact q.naturality a }
  have hp₀_fac (n : SimplexCategoryᵒᵖ) :
      (reflectionAdjunction (C := C)).unit.app (Q.obj n) ≫ (p₀.app n).hom = q.app n := by
    have h := ((reflectionAdjunction (C := C)).homEquiv (Q.obj n) (F.obj n)).apply_symm_apply (q.app n)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have hP₀_cof : letI := str; IsCofibrant (reindexStrict.functor.obj P₀) := by
    let := amb
    let := str
    have := hQsmall_cof
    have : IsCofibrant (Qsmall ⋙ reflection) :=
      isCofibrant_leftAdjoint_of_isQuillen (reflectionWhisker_isQuillen (C := C)) Qsmall
    have hiso : Qsmall ⋙ reflection ≅ reindexStrict.functor.obj P₀ := Iso.refl _
    exact isCofibrant_of_iso hiso
  have hunit_n_we (n : SimplexCategoryᵒᵖ) (c : C) :
      simplicialGeometricWeakEquivalences
        (((reflectionAdjunction (C := C)).unit.app (Q.obj n)).app c) := by
    let := projectiveKanQuillenModelCategory C
    have hQcof : IsCofibrant (Q.obj n) :=
      evalAtDegreeAmbient_isCofibrant Qsmall hQsmall_cof (AsSmall.up.obj n)
    have hFn_pres : PreservesFiniteProducts (F.obj n).obj := (F.obj n).property
    have hQ_wp : WeaklyPreservesFiniteProducts (Q.obj n) :=
      (weaklyPreservesFiniteProducts_iff_of_weakEquivalence (q.app n) (hq_we n)).2
        (weaklyPreservesFiniteProducts_of_preserves (F.obj n).obj)
    have hu := unit_weakEquivalence (Q.obj n) hQ_wp
    exact (projectiveKanQuillenModelCategory_geometricWeakEquivalences C ▸
      (weakEquivalence_iff _).1 hu :
        simplicialGeometricWeakEquivalences.functorCategory C _) c
  have hp₀_we : letI := str; weakEquivalences (SmallSimplicialDiagram C) (reindexStrict.functor.map p₀) := by
    let := str
    rw [projectiveStrictModelCategory_weakEquivalences]
    intro m c
    let := kanQuillenModelCategory.{u}
    have hcomp : (((reflectionAdjunction (C := C)).unit.app (Q.obj (AsSmall.down.obj m))).app c) ≫
        ((reindexStrict.functor.map p₀).app m).hom.app c = (q.app (AsSmall.down.obj m)).app c :=
      congrArg (fun g : Q.obj (AsSmall.down.obj m) ⟶ (F.obj (AsSmall.down.obj m)).obj ↦
        g.app c) (hp₀_fac (AsSmall.down.obj m))
    exact (weakEquivalences SSet.{u}).of_precomp
      (((reflectionAdjunction (C := C)).unit.app (Q.obj (AsSmall.down.obj m))).app c)
      (((reindexStrict.functor.map p₀).app m).hom.app c)
      (show weakEquivalences SSet.{u} _ from hunit_n_we (AsSmall.down.obj m) c)
      (show weakEquivalences SSet.{u} _ by rw [hcomp]; exact hq_we (AsSmall.down.obj m) c)
  have hcolQ_cof : letI := projectiveKanQuillenModelCategory C; IsCofibrant (colimit Q) := by
    let := amb
    let := projectiveKanQuillenModelCategory C
    have := hQsmall_cof
    have : IsCofibrant (colimit Qsmall) :=
      isCofibrant_leftAdjoint_of_isQuillen (colimAmbient_isQuillen (C := C)) Qsmall
    let : (AsSmall.up : SimplexCategoryᵒᵖ ⥤ BisimplicialDiagonal.SmallIndex.{u}).IsEquivalence :=
      (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).isEquivalence_functor
    let e : colimit Q ≅ colimit Qsmall :=
      Functor.Final.colimitIso (AsSmall.up : SimplexCategoryᵒᵖ ⥤ BisimplicialDiagonal.SmallIndex.{u}) Qsmall
    exact isCofibrant_of_iso e.symm
  let Q_eval (c : C) : BisimplicialDiagonal.Diagram.{u} :=
    Q ⋙ (CategoryTheory.evaluation C SSet.{u}).obj c
  let eEval (c : C) : colimit (Q_eval c) ≅ (colimit Q).obj c :=
    (colimit.isColimit (Q_eval c)).coconePointUniqueUpToIso
      (Limits.isColimitOfPreserves ((CategoryTheory.evaluation C SSet.{u}).obj c)
        (colimit.isColimit Q))
  have heEval_ι (c : C) (n : SimplexCategoryᵒᵖ) :
      colimit.ι (Q_eval c) n ≫ (eEval c).hom = (colimit.ι Q n).app c :=
    (colimit.isColimit (Q_eval c)).comp_coconePointUniqueUpToIso_hom
      (Limits.isColimitOfPreserves ((CategoryTheory.evaluation C SSet.{u}).obj c)
        (colimit.isColimit Q)) n
  let diagQ : C ⥤ SSet.{u} :=
    { obj c := BisimplicialDiagonal.diagonal.obj (Q_eval c)
      map {c₁ c₂} g := BisimplicialDiagonal.diagonal.map
        (Functor.whiskerLeft Q ((CategoryTheory.evaluation C SSet.{u}).map g))
      map_id c := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        change ((Q.obj n).map (𝟙 c)).app n x = x; rw [(Q.obj n).map_id]; rfl
      map_comp g h := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        change ((Q.obj n).map (g ≫ h)).app n x = ((Q.obj n).map h).app n (((Q.obj n).map g).app n x)
        rw [(Q.obj n).map_comp]; rfl }
  let diagQToColQ : diagQ ⟶ colimit Q :=
    { app c := diagAugmentation (Q_eval c) ≫ (eEval c).hom
      naturality {c₁ c₂} g := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        have h1 (c : C) : (diagAugmentation (Q_eval c) ≫ (eEval c).hom).app n =
            ((colimit.ι Q n).app c).app n := by
          change (colimit.ι (Q_eval c) n).app n ≫ (eEval c).hom.app n = _
          rw [← NatTrans.comp_app, heEval_ι c n]
        change ((diagQ.map g).app n ≫ (diagAugmentation (Q_eval c₂) ≫ (eEval c₂).hom).app n) x =
          ((diagAugmentation (Q_eval c₁) ≫ (eEval c₁).hom).app n ≫ ((colimit Q).map g).app n) x
        rw [h1 c₁, h1 c₂]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((colimit.ι Q n).naturality g) n) x }
  let diagQToDiagF : diagQ ⟶ (diagonal.obj F).obj :=
    { app c := BisimplicialDiagonal.diagonal.map
        (Functor.whiskerRight q ((CategoryTheory.evaluation C SSet.{u}).obj c))
      naturality {c₁ c₂} g := by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app ((q.app n).naturality g) n) x }
  have hdiagQToColQ_we (c : C) : simplicialGeometricWeakEquivalences (diagQToColQ.app c) := by
    let := kanQuillenModelCategory.{u}
    have hQc_cof : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
        IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj (Q_eval c)) :=
      evalAtObjAmbient_isCofibrant Qsmall hQsmall_cof c
    exact (weakEquivalences SSet.{u}).comp_mem _ _
      (show weakEquivalences SSet.{u} _ from bisimplicialAugmentation_weak_of_isCofibrant (Q_eval c) hQc_cof)
      (MorphismProperty.isomorphisms_le_of_containsIdentities (weakEquivalences SSet.{u}) _ inferInstance)
  have hdiagQToDiagF_we (c : C) : simplicialGeometricWeakEquivalences (diagQToDiagF.app c) :=
    bisimplicialDiagonal_weakEquivalence _ fun n ↦ hq_we n c
  have hcolQ_wp : WeaklyPreservesFiniteProducts (colimit Q) := by
    let : PreservesFiniteProducts (diagonal.obj F).obj := (diagonal.obj F).property
    have hF_wp : WeaklyPreservesFiniteProducts (diagonal.obj F).obj :=
      weaklyPreservesFiniteProducts_of_preserves (diagonal.obj F).obj
    have hdiag_wp : WeaklyPreservesFiniteProducts diagQ :=
      (weaklyPreservesFiniteProducts_iff_of_weakEquivalence diagQToDiagF hdiagQToDiagF_we).2 hF_wp
    exact (weaklyPreservesFiniteProducts_iff_of_weakEquivalence diagQToColQ hdiagQToColQ_we).1 hdiag_wp
  have hunit_colQ_we (c : C) :
      simplicialGeometricWeakEquivalences
        (((reflectionAdjunction (C := C)).unit.app (colimit Q)).app c) := by
    let := projectiveKanQuillenModelCategory C
    have := hcolQ_cof
    exact (projectiveKanQuillenModelCategory_geometricWeakEquivalences C ▸
      (weakEquivalence_iff _).1 (unit_weakEquivalence (colimit Q) hcolQ_wp) :
        simplicialGeometricWeakEquivalences.functorCategory C _) c
  let ηQ : Q ⟶ P₀ ⋙ inclusion C :=
    { app n := (reflectionAdjunction (C := C)).unit.app (Q.obj n)
      naturality {m n} a := (reflectionAdjunction (C := C)).unit.naturality (Q.map a) }
  let : (reflection (C := C)).IsLeftAdjoint := (reflectionAdjunction (C := C)).isLeftAdjoint
  let eCol : reflection.obj (colimit Q) ≅ strictColimit P₀ :=
    (Limits.isColimitOfPreserves reflection (colimit.isColimit Q)).coconePointUniqueUpToIso
      (strictColimitIsColimit P₀)
  have heCol_ι (n : SimplexCategoryᵒᵖ) :
      reflection.map (colimit.ι Q n) ≫ eCol.hom = strictColimitι P₀ n :=
    (Limits.isColimitOfPreserves reflection (colimit.isColimit Q)).comp_coconePointUniqueUpToIso_hom
      (strictColimitIsColimit P₀) n
  have haugP₀_we : weakEquivalences (Diagram C) (augmentation P₀) := by
    rw [weakEquivalences_iff]
    intro c
    let := kanQuillenModelCategory.{u}
    have hsq : BisimplicialDiagonal.diagonal.map
          (Functor.whiskerRight ηQ ((CategoryTheory.evaluation C SSet.{u}).obj c)) ≫
          ((augmentation P₀).hom).app c =
        diagQToColQ.app c ≫
          ((reflectionAdjunction (C := C)).unit.app (colimit Q)).app c ≫
          (eCol.hom.hom).app c := by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      have h1 : (diagQToColQ.app c).app n x = ((colimit.ι Q n).app c).app n x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (heEval_ι c n) n) x
      have hLHS : (BisimplicialDiagonal.diagonal.map
          (Functor.whiskerRight ηQ ((CategoryTheory.evaluation C SSet.{u}).obj c)) ≫
          ((augmentation P₀).hom).app c).app n x =
          (((strictColimitι P₀ n).hom).app c).app n
            ((((reflectionAdjunction (C := C)).unit.app (Q.obj n)).app c).app n x) := by
        change ((diagAugmentation (evalDiagram P₀ c) ≫ colimitEvalComparison P₀ c).app n)
          ((((reflectionAdjunction (C := C)).unit.app (Q.obj n)).app c).app n x) = _
        rw [augmentation_app_eq P₀ c n]
        rfl
      rw [hLHS]
      change _ = ((eCol.hom.hom).app c).app n
        ((((reflectionAdjunction (C := C)).unit.app (colimit Q)).app c).app n
          ((diagQToColQ.app c).app n x))
      rw [h1]
      have hnat := congrArg (fun g : Q.obj n ⟶ (reflection.obj (colimit Q)).obj ↦ (g.app c).app n x)
        ((reflectionAdjunction (C := C)).unit.naturality (colimit.ι Q n))
      change (((colimit.ι Q n ≫ (reflectionAdjunction (C := C)).unit.app (colimit Q)).app c).app n x) =
        ((((reflectionAdjunction (C := C)).unit.app (Q.obj n) ≫
          (reflection.map (colimit.ι Q n)).hom).app c).app n x)
        at hnat
      have h2 := congrArg ((eCol.hom.hom).app c |>.app n) hnat
      have h3 := congrArg (fun g : reflection.obj (Q.obj n) ⟶ strictColimit P₀ ↦
        (g.hom.app c).app n ((((reflectionAdjunction (C := C)).unit.app (Q.obj n)).app c).app n x))
        (heCol_ι n)
      exact h3.symm.trans h2.symm
    have hL : weakEquivalences SSet.{u} (BisimplicialDiagonal.diagonal.map
        (Functor.whiskerRight ηQ ((CategoryTheory.evaluation C SSet.{u}).obj c))) :=
      bisimplicialDiagonal_weakEquivalence _ fun n ↦ hunit_n_we n c
    have hR : weakEquivalences SSet.{u}
        (diagQToColQ.app c ≫
          ((reflectionAdjunction (C := C)).unit.app (colimit Q)).app c ≫
          (eCol.hom.hom).app c) :=
      (weakEquivalences SSet.{u}).comp_mem _ _ (show weakEquivalences SSet.{u} _ from hdiagQToColQ_we c)
        ((weakEquivalences SSet.{u}).comp_mem _ _ (show weakEquivalences SSet.{u} _ from hunit_colQ_we c)
          (MorphismProperty.isomorphisms_le_of_containsIdentities (weakEquivalences SSet.{u}) _
            (show IsIso ((eCol.hom.hom).app c) from inferInstance)))
    exact (weakEquivalences SSet.{u}).of_precomp _ _ hL (hsq.symm ▸ hR)
  exact ⟨P₀, p₀, hP₀_cof, hp₀_we, haugP₀_we⟩

/-- Ken Brown's lemma for a left Quillen functor on weak equivalences between cofibrant objects. -/
private theorem map_cofibrant_weakEquivalence
    {𝒜 : Type*} [Category* 𝒜] [ModelCategory 𝒜]
    {ℬ : Type*} [Category* ℬ] [ModelCategory ℬ]
    {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ 𝒜} {adj : F ⊣ G}
    (h : IsQuillenAdjunction adj)
    {X Y : 𝒜} [IsCofibrant X] [IsCofibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  let fac := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization f))
  have hi : trivialCofibrations 𝒜 fac.i :=
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 fac.hi, inferInstance⟩
  have hs : trivialCofibrations 𝒜 fac.s := (mem_trivialCofibrations_iff _).2
    ⟨inferInstance, inferInstance⟩
  have : WeakEquivalence (F.map fac.i) :=
    ((mem_trivialCofibrations_iff _).1 (h.map_trivialCofibration _ hi)).2
  have : WeakEquivalence (F.map fac.s) :=
    ((mem_trivialCofibrations_iff _).1 (h.map_trivialCofibration _ hs)).2
  have : WeakEquivalence (F.map fac.p) :=
    weakEquivalence_of_precomp_of_fac (by
      rw [← F.map_comp, fac.s_p, F.map_id] : F.map fac.s ≫ F.map fac.p = 𝟙 _)
  have eq := F.congr_map fac.fac
  rw [F.map_comp] at eq
  rw [← eq]
  infer_instance

/-- For any projectively cofibrant simplicial diagram `P : SimplicialDiagram C`, the augmentation
`augmentation P : diagonal.obj P ⟶ strictColimit P` is a weak equivalence in `Diagram C`. -/
theorem augmentation_weakEquivalence_of_isCofibrant (P : SimplicialDiagram C)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    letI := modelCategory (C := C)
    weakEquivalences (Diagram C) (augmentation P) := by
  let str := projectiveStrictModelCategory (C := C)
  let modC := modelCategory (C := C)
  obtain ⟨P₀, p₀, hP₀_cof, hp₀_we, haugP₀_we⟩ :=
    exists_reflected_resolution_augmentation_weak P
  let Pres_small : SmallSimplicialDiagram C :=
    @CofibrantObject.HoCat.resolutionObj _ _ str (reindexStrict.functor.obj P)
  let rsmall : Pres_small ⟶ reindexStrict.functor.obj P :=
    @CofibrantObject.HoCat.pResolutionObj _ _ str (reindexStrict.functor.obj P)
  have hPres_cof : letI := str; IsCofibrant Pres_small := by
    let := str
    infer_instance
  have hr_tf : letI := str; trivialFibrations (SmallSimplicialDiagram C) rsmall := by
    let := str
    exact (mem_trivialFibrations_iff rsmall).2 ⟨inferInstance, inferInstance⟩
  have hlift_u : HasLiftingProperty (initial.to (reindexStrict.functor.obj P₀)) rsmall := by
    let := str
    exact (cofibrations_rlp (C := SmallSimplicialDiagram C) ▸ hr_tf) _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hP₀_cof))
  have hsqU : CommSq (initial.to Pres_small) (initial.to (reindexStrict.functor.obj P₀))
      rsmall (reindexStrict.functor.map p₀) := ⟨by apply initial.hom_ext⟩
  obtain ⟨sqU⟩ := (hlift_u.sq_hasLift hsqU).exists_lift
  let Pres : SimplicialDiagram C := reindexStrict.inverse.obj Pres_small
  let r : Pres ⟶ P :=
    { app n := rsmall.app (AsSmall.up.obj n)
      naturality {n₁ n₂} a := rsmall.naturality (AsSmall.up.map a) }
  have hr_map : reindexStrict.functor.map r = rsmall := rfl
  let u : P₀ ⟶ Pres :=
    { app n := sqU.l.app (AsSmall.up.obj n)
      naturality {n₁ n₂} a := sqU.l.naturality (AsSmall.up.map a) }
  have hur : u ≫ r = p₀ :=
    NatTrans.ext (funext fun n ↦ NatTrans.congr_app sqU.fac_right (AsSmall.up.obj n))
  have hu_we : letI := str; weakEquivalences (SmallSimplicialDiagram C) (reindexStrict.functor.map u) := by
    let := str
    have hr_we : weakEquivalences (SmallSimplicialDiagram C) (reindexStrict.functor.map r) := by
      rw [hr_map]
      exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 hr_tf).2
    exact (weakEquivalences (SmallSimplicialDiagram C)).of_postcomp _ _ hr_we
      ((reindexStrict.functor.map_comp u r).symm.trans (congrArg reindexStrict.functor.map hur) ▸ hp₀_we)
  have hcol_u_we : letI := modC; weakEquivalences (Diagram C) (strictColimitMap u) := by
    let := str
    let := modC
    have : IsCofibrant (reindexStrict.functor.obj P₀) := hP₀_cof
    have : IsCofibrant (reindexStrict.functor.obj Pres) := hPres_cof
    have : WeakEquivalence (reindexStrict.functor.map u) := (weakEquivalence_iff _).2 hu_we
    have hkb := map_cofibrant_weakEquivalence (colimStrict_isQuillen (C := C))
      (reindexStrict.functor.map u)
    let : (AsSmall.up : SimplexCategoryᵒᵖ ⥤ BisimplicialDiagonal.SmallIndex.{u}).IsEquivalence :=
      (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).isEquivalence_functor
    let e₀ : strictColimit P₀ ≅ colimit (reindexStrict.functor.obj P₀) :=
      (strictColimitIsColimit P₀).coconePointUniqueUpToIso
        ((Functor.Final.isColimitWhiskerEquiv AsSmall.up _).2
          (colimit.isColimit (reindexStrict.functor.obj P₀)))
    let e₁ : strictColimit Pres ≅ colimit (reindexStrict.functor.obj Pres) :=
      (strictColimitIsColimit Pres).coconePointUniqueUpToIso
        ((Functor.Final.isColimitWhiskerEquiv AsSmall.up _).2
          (colimit.isColimit (reindexStrict.functor.obj Pres)))
    have hcomm : strictColimitMap u ≫ e₁.hom =
        e₀.hom ≫ Limits.colimMap (reindexStrict.functor.map u) := by
      apply (strictColimitIsColimit P₀).hom_ext
      intro n
      have hfac₀ : strictColimitι P₀ n ≫ e₀.hom =
          colimit.ι (reindexStrict.functor.obj P₀) (AsSmall.up.obj n) :=
        (strictColimitIsColimit P₀).comp_coconePointUniqueUpToIso_hom
          ((Functor.Final.isColimitWhiskerEquiv AsSmall.up _).2
            (colimit.isColimit (reindexStrict.functor.obj P₀))) n
      have hfac₁ : strictColimitι Pres n ≫ e₁.hom =
          colimit.ι (reindexStrict.functor.obj Pres) (AsSmall.up.obj n) :=
        (strictColimitIsColimit Pres).comp_coconePointUniqueUpToIso_hom
          ((Functor.Final.isColimitWhiskerEquiv AsSmall.up _).2
            (colimit.isColimit (reindexStrict.functor.obj Pres))) n
      change (strictColimitι P₀ n ≫ strictColimitMap u) ≫ e₁.hom =
        (strictColimitι P₀ n ≫ e₀.hom) ≫ Limits.colimMap (reindexStrict.functor.map u)
      rw [strictColimitι_comp_map, Category.assoc, hfac₁, hfac₀]
      exact (Limits.ι_colimMap (reindexStrict.functor.map u) (AsSmall.up.obj n)).symm
    have hkb' : weakEquivalences (Diagram C) (Limits.colimMap (reindexStrict.functor.map u)) :=
      (weakEquivalence_iff _).1 hkb
    have heq : strictColimitMap u =
        e₀.hom ≫ Limits.colimMap (reindexStrict.functor.map u) ≫ e₁.inv := by
      rw [← Category.assoc, ← hcomm, Category.assoc, e₁.hom_inv_id, Category.comp_id]
    rw [heq]
    exact (weakEquivalences (Diagram C)).comp_mem _ _
      (MorphismProperty.isomorphisms_le_of_containsIdentities _ _ inferInstance)
      ((weakEquivalences (Diagram C)).comp_mem _ _ hkb'
        (MorphismProperty.isomorphisms_le_of_containsIdentities _ _ inferInstance))
  have hdiag_u_we : letI := modC; weakEquivalences (Diagram C) (diagonal.map u) :=
    diagonal_map_weakEquivalence u fun n c ↦
      (projectiveStrictModelCategory_weakEquivalences _).1 hu_we (AsSmall.up.obj n) c
  have haug_Pres_we : letI := modC; weakEquivalences (Diagram C) (augmentation Pres) := by
    let := modC
    have hsq := augmentation_naturality u
    exact (weakEquivalences (Diagram C)).of_precomp _ _ hdiag_u_we
      (hsq.symm ▸ (weakEquivalences (Diagram C)).comp_mem _ _ haugP₀_we hcol_u_we)
  have hlift_s : HasLiftingProperty (initial.to (reindexStrict.functor.obj P)) rsmall := by
    let := str
    exact (cofibrations_rlp (C := SmallSimplicialDiagram C) ▸ hr_tf) _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hP))
  have hsqS : CommSq (initial.to Pres_small) (initial.to (reindexStrict.functor.obj P))
      rsmall (𝟙 (reindexStrict.functor.obj P)) := ⟨by apply initial.hom_ext⟩
  obtain ⟨sqS⟩ := (hlift_s.sq_hasLift hsqS).exists_lift
  let s : P ⟶ Pres :=
    { app n := sqS.l.app (AsSmall.up.obj n)
      naturality {n₁ n₂} a := sqS.l.naturality (AsSmall.up.map a) }
  have hsr : s ≫ r = 𝟙 P :=
    NatTrans.ext (funext fun n ↦ NatTrans.congr_app sqS.fac_right (AsSmall.up.obj n))
  let hret : RetractArrow (augmentation P) (augmentation Pres) :=
    { i := Arrow.homMk (diagonal.map s) (strictColimitMap s) (augmentation_naturality s)
      r := Arrow.homMk (diagonal.map r) (strictColimitMap r) (augmentation_naturality r)
      retract := by
        apply Arrow.hom_ext
        · change diagonal.map s ≫ diagonal.map r = 𝟙 _
          rw [← diagonal.map_comp, hsr, diagonal.map_id]
        · change strictColimitMap s ≫ strictColimitMap r = 𝟙 _
          rw [← strictColimitMap_comp, hsr, strictColimitMap_id] }
  let := modC
  exact (weakEquivalences (Diagram C)).of_retract hret haug_Pres_we

/-! ### HTT Proposition 5.5.9.14: homotopy colimit of simplicial objects equals diagonal -/

/-- The projectively cofibrant replacement of `F : SimplicialDiagram C` in
`projectiveStrictModelCategory`. -/
def projectiveResolution (F : SimplicialDiagram C) : SimplicialDiagram C :=
  letI := projectiveStrictModelCategory (C := C)
  reindexStrict.inverse.obj (CofibrantObject.HoCat.resolutionObj (reindexStrict.functor.obj F))

/-- The projective trivial fibration `projectiveResolution F ⟶ F`. -/
def projectiveResolutionTo (F : SimplicialDiagram C) : projectiveResolution F ⟶ F :=
  letI := projectiveStrictModelCategory (C := C)
  reindexStrict.inverse.map (CofibrantObject.HoCat.pResolutionObj (reindexStrict.functor.obj F)) ≫
    reindexStrict.unitIso.inv.app F

theorem projectiveResolution_isCofibrant (F : SimplicialDiagram C) :
    letI := projectiveStrictModelCategory (C := C)
    IsCofibrant (reindexStrict.functor.obj (projectiveResolution F)) := by
  let := projectiveStrictModelCategory (C := C)
  change IsCofibrant (CofibrantObject.HoCat.resolutionObj (reindexStrict.functor.obj F))
  infer_instance

theorem projectiveResolutionTo_trivialKanFibration (F : SimplicialDiagram C)
    (n : SimplexCategoryᵒᵖ) (c : C) :
    trivialKanFibrations (((projectiveResolutionTo F).app n).hom.app c) := by
  let := projectiveStrictModelCategory (C := C)
  let p := CofibrantObject.HoCat.pResolutionObj (reindexStrict.functor.obj F)
  have hp : trivialFibrations (SmallSimplicialDiagram C) p :=
    (mem_trivialFibrations_iff p).2 ⟨inferInstance, inferInstance⟩
  have h := (projectiveStrictModelCategory_trivialFibrations p).1 hp (AsSmall.up.obj n) c
  have hi : IsIso (((reindexStrict.unitIso.inv.app F).app n).hom.app c) :=
    ((ProductPreservingDiagramSimplicial.evaluationAt c).mapIso
      (((CategoryTheory.evaluation SimplexCategoryᵒᵖ (Diagram C)).obj n).mapIso
        (reindexStrict.unitIso.app F).symm)).isIso_hom
  unfold projectiveResolutionTo
  change trivialKanFibrations
    ((p.app (AsSmall.up.obj n)).hom.app c ≫ ((reindexStrict.unitIso.inv.app F).app n).hom.app c)
  exact trivialKanFibrations.comp_mem _ _ h
    (MorphismProperty.isomorphisms_le_of_containsIdentities trivialKanFibrations _ hi)

theorem projectiveResolutionTo_weakEquivalence (F : SimplicialDiagram C)
    (n : SimplexCategoryᵒᵖ) (c : C) :
    simplicialGeometricWeakEquivalences (((projectiveResolutionTo F).app n).hom.app c) := by
  let := kanQuillenModelCategory.{u}
  have h3 : trivialFibrations SSet.{u} (((projectiveResolutionTo F).app n).hom.app c) := by
    rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
    exact projectiveResolutionTo_trivialKanFibration F n c
  exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 h3).2

/-- The homotopy colimit of a simplicial object `F : SimplicialDiagram C` in
`StrictHomotopyCategory C`, represented by `strictColimit (projectiveResolution F)`. -/
abbrev homotopyColimit (F : SimplicialDiagram C) : StrictHomotopyCategory C :=
  (toStrictHomotopyCategory C).obj (strictColimit (projectiveResolution F))

private theorem isIso_toStrictHomotopyCategory_augmentation (P : SimplicialDiagram C)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    IsIso ((toStrictHomotopyCategory C).map (augmentation P)) := by
  let := (modelCategory (C := C)).categoryWithWeakEquivalences
  exact Localization.inverts (toStrictHomotopyCategory C) (weakEquivalences (Diagram C)) _
    (augmentation_weakEquivalence_of_isCofibrant P hP)

/-- The canonical comparison morphism `γ : hocolim F ⟶ |F|` in `StrictHomotopyCategory C`
(Corollary A.2.9.30 / HTT Proposition 5.5.9.14), formed by inverting the augmentation leg on
`projectiveResolution F` and composing with the diagonal replacement leg. -/
def gamma (F : SimplicialDiagram C) :
    homotopyColimit F ⟶ (toStrictHomotopyCategory C).obj (diagonal.obj F) :=
  letI := isIso_toStrictHomotopyCategory_augmentation (projectiveResolution F)
    (projectiveResolution_isCofibrant F)
  inv ((toStrictHomotopyCategory C).map (augmentation (projectiveResolution F))) ≫
    (toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F))

/-- `gamma F` composes with the augmentation leg to yield the diagonal replacement leg. -/
theorem gamma_fac (F : SimplicialDiagram C) :
    (toStrictHomotopyCategory C).map (augmentation (projectiveResolution F)) ≫ gamma F =
      (toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F)) := by
  let := isIso_toStrictHomotopyCategory_augmentation (projectiveResolution F)
    (projectiveResolution_isCofibrant F)
  change (toStrictHomotopyCategory C).map (augmentation (projectiveResolution F)) ≫
    inv ((toStrictHomotopyCategory C).map (augmentation (projectiveResolution F))) ≫
      (toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F)) = _
  rw [IsIso.hom_inv_id_assoc]

/-- **HTT Proposition 5.5.9.14**: for every simplicial object `F` of `Diagram C`, the canonical
comparison `gamma F : homotopyColimit F ⟶ |F|` is an isomorphism in `StrictHomotopyCategory C`. -/
theorem isIso_gamma (F : SimplicialDiagram C) : IsIso (gamma F) := by
  let := (modelCategory (C := C)).categoryWithWeakEquivalences
  let := isIso_toStrictHomotopyCategory_augmentation (projectiveResolution F)
    (projectiveResolution_isCofibrant F)
  have : IsIso ((toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F))) :=
    Localization.inverts (toStrictHomotopyCategory C) (weakEquivalences (Diagram C)) _
      (diagonal_map_weakEquivalence (projectiveResolutionTo F)
        (projectiveResolutionTo_weakEquivalence F))
  change IsIso (inv ((toStrictHomotopyCategory C).map (augmentation (projectiveResolution F))) ≫
    (toStrictHomotopyCategory C).map (diagonal.map (projectiveResolutionTo F)))
  infer_instance

/-- Resolution-independent form of **HTT Proposition 5.5.9.14**: for any projectively cofibrant
replacement `p : P ⟶ F` in `SimplicialDiagram C`, the canonical comparison
`gammaOf p : strictColimit P ⟶ diagonal.obj F` in `StrictHomotopyCategory C` is an isomorphism. -/
def gammaOf {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    (toStrictHomotopyCategory C).obj (strictColimit P) ⟶
      (toStrictHomotopyCategory C).obj (diagonal.obj F) :=
  letI := isIso_toStrictHomotopyCategory_augmentation P hP
  inv ((toStrictHomotopyCategory C).map (augmentation P)) ≫
    (toStrictHomotopyCategory C).map (diagonal.map p)

theorem gammaOf_fac {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P)) :
    (toStrictHomotopyCategory C).map (augmentation P) ≫ gammaOf p hP =
      (toStrictHomotopyCategory C).map (diagonal.map p) := by
  let := isIso_toStrictHomotopyCategory_augmentation P hP
  change (toStrictHomotopyCategory C).map (augmentation P) ≫
    inv ((toStrictHomotopyCategory C).map (augmentation P)) ≫
      (toStrictHomotopyCategory C).map (diagonal.map p) = _
  rw [IsIso.hom_inv_id_assoc]

theorem isIso_gammaOf {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) :
    IsIso (gammaOf p hP) := by
  let := (modelCategory (C := C)).categoryWithWeakEquivalences
  let := isIso_toStrictHomotopyCategory_augmentation P hP
  have : IsIso ((toStrictHomotopyCategory C).map (diagonal.map p)) :=
    Localization.inverts (toStrictHomotopyCategory C) (weakEquivalences (Diagram C)) _
      (diagonal_map_weakEquivalence p hp)
  change IsIso (inv ((toStrictHomotopyCategory C).map (augmentation P)) ≫
    (toStrictHomotopyCategory C).map (diagonal.map p))
  infer_instance

/-! ### HTT Lemma 5.5.9.15: evaluation preserves homotopy colimits of simplicial objects -/

private theorem evaluationAt_inverts (c : C) :
    letI := (modelCategory (C := C)).categoryWithWeakEquivalences
    (weakEquivalences (Diagram C)).IsInvertedBy
      (ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory) := by
  let := (modelCategory (C := C)).categoryWithWeakEquivalences
  intro X Y p hp
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    ((weakEquivalences_iff p).1 hp c)

/-- The derived evaluation functor `StrictHomotopyCategory C ⥤ KanHomotopyCategory` at `c : C`,
induced by `ProductPreservingDiagramSimplicial.evaluationAt c : Diagram C ⥤ SSet.{u}`. -/
def derivedEval (c : C) : StrictHomotopyCategory C ⥤ KanHomotopyCategory.{u} :=
  letI := (modelCategory (C := C)).categoryWithWeakEquivalences
  Localization.lift (ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory)
    (evaluationAt_inverts c) (toStrictHomotopyCategory C)

/-- The canonical natural isomorphism identifying
`ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory` with
`toStrictHomotopyCategory C ⋙ derivedEval c`. -/
def derivedEvalIso (c : C) :
    ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory ≅
      toStrictHomotopyCategory C ⋙ derivedEval c :=
  letI := (modelCategory (C := C)).categoryWithWeakEquivalences
  (Localization.fac (ProductPreservingDiagramSimplicial.evaluationAt c ⋙ toKanHomotopyCategory)
    (evaluationAt_inverts c) (toStrictHomotopyCategory C)).symm

omit [HasFiniteProducts C] in
/-- Existence of a lift of any projectively cofibrant replacement `q : Q ⟶ evalDiagram F c` along
a levelwise trivial Kan fibration `p : P ⟶ F` in `SimplicialDiagram C` (such as
`projectiveResolutionTo F`). -/
theorem exists_evalLift_of_trivialKanFibration {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F) (hp : ∀ n c', trivialKanFibrations ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    ∃ l : Q ⟶ evalDiagram P c, l ≫ evalDiagramMap p c = q := by
  let modI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u}
  let reindexB : BisimplicialDiagonal.Diagram.{u} ≌
      (BisimplicialDiagonal.SmallIndex.{u} ⥤ SSet.{u}) :=
    (AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft
  have htf : letI := modI;
      trivialFibrations (BisimplicialDiagonal.SmallIndex.{u} ⥤ SSet.{u})
        (reindexB.functor.map (evalDiagramMap p c)) := by
    let := modI
    have hfib : fibrations (BisimplicialDiagonal.SmallIndex.{u} ⥤ SSet.{u})
        (reindexB.functor.map (evalDiagramMap p c)) := by
      rw [projectiveKanQuillenModelCategory_fibrations]
      intro m
      let := kanQuillenModelCategory.{u}
      have htf_m : trivialFibrations SSet.{u} ((p.app (AsSmall.down.obj m)).hom.app c) := by
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
        exact hp (AsSmall.down.obj m) c
      exact (fibration_iff _).1 ((mem_trivialFibrations_iff _).1 htf_m).1
    have hwe : weakEquivalences (BisimplicialDiagonal.SmallIndex.{u} ⥤ SSet.{u})
        (reindexB.functor.map (evalDiagramMap p c)) := by
      rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences]
      intro m
      let := kanQuillenModelCategory.{u}
      have htf_m : trivialFibrations SSet.{u} ((p.app (AsSmall.down.obj m)).hom.app c) := by
        rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq, SSet.rlp_monomorphisms]
        exact hp (AsSmall.down.obj m) c
      exact (weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1 htf_m).2
    exact (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 hfib, (weakEquivalence_iff _).2 hwe⟩
  have hlift : HasLiftingProperty (initial.to (reindexB.functor.obj Q))
      (reindexB.functor.map (evalDiagramMap p c)) := by
    let := modI
    exact (cofibrations_rlp (C := BisimplicialDiagonal.SmallIndex.{u} ⥤ SSet.{u}) ▸ htf) _
      ((cofibration_iff _).1 ((isCofibrant_iff _).1 hQ))
  have hsq : CommSq (initial.to (reindexB.functor.obj (evalDiagram P c)))
      (initial.to (reindexB.functor.obj Q))
      (reindexB.functor.map (evalDiagramMap p c))
      (reindexB.functor.map q) := ⟨by apply initial.hom_ext⟩
  obtain ⟨sq⟩ := (hlift.sq_hasLift hsq).exists_lift
  refine ⟨{ app n := sq.l.app (AsSmall.up.obj n)
            naturality {n₁ n₂} a := sq.l.naturality (AsSmall.up.map a) }, ?_⟩
  exact NatTrans.ext (funext fun n ↦ NatTrans.congr_app sq.fac_right (AsSmall.up.obj n))

/-- For any projectively cofibrant replacement `q : Q ⟶ D` of a bisimplicial set `D`, the
canonical comparison `colimit Q ⟶ diagonal.obj D` in `KanHomotopyCategory`, formed by inverting
`diagAugmentation Q : diagonal.obj Q ⟶ colimit Q` and composing with `diagonal.map q`. -/
def bisimplicialGammaOf {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    toKanHomotopyCategory.obj (colimit Q) ⟶
      toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj D) :=
  letI := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (bisimplicialAugmentation_weak_of_isCofibrant Q hQ)
  inv (toKanHomotopyCategory.map (diagAugmentation Q)) ≫
    toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q)

theorem bisimplicialGammaOf_fac {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q)) :
    toKanHomotopyCategory.map (diagAugmentation Q) ≫ bisimplicialGammaOf q hQ =
      toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q) := by
  let := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (bisimplicialAugmentation_weak_of_isCofibrant Q hQ)
  change toKanHomotopyCategory.map (diagAugmentation Q) ≫
    inv (toKanHomotopyCategory.map (diagAugmentation Q)) ≫
      toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q) = _
  rw [IsIso.hom_inv_id_assoc]

theorem isIso_bisimplicialGammaOf {D Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ D)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n)) :
    IsIso (bisimplicialGammaOf q hQ) := by
  let := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (bisimplicialAugmentation_weak_of_isCofibrant Q hQ)
  have : IsIso (toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (bisimplicialDiagonal_weakEquivalence q hq)
  change IsIso (inv (toKanHomotopyCategory.map (diagAugmentation Q)) ≫
    toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q))
  infer_instance

/-- **HTT Lemma 5.5.9.15 (simplicial-set level)**: for any projectively cofibrant replacements
`p : P ⟶ F` in `SimplicialDiagram C` and `q : Q ⟶ evalDiagram F c` in
`BisimplicialDiagonal.Diagram` and any lift `l : Q ⟶ evalDiagram P c` over `evalDiagram F c`,
the induced colimit-evaluation comparison `colimit Q ⟶ (strictColimit P).obj.obj c` is a
geometric weak equivalence. -/
theorem colimitEvalLift_weakEquivalence {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c', simplicialGeometricWeakEquivalences ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    simplicialGeometricWeakEquivalences (Limits.colimMap l ≫ colimitEvalComparison P c) := by
  let := kanQuillenModelCategory.{u}
  have hl_we : ∀ n, simplicialGeometricWeakEquivalences (l.app n) := fun n ↦ by
    have hcomp : l.app n ≫ (p.app n).hom.app c = q.app n := NatTrans.congr_app hl n
    exact (weakEquivalences SSet.{u}).of_postcomp (l.app n) ((p.app n).hom.app c)
      (show weakEquivalences SSet.{u} ((p.app n).hom.app c) from hp n c)
      (show weakEquivalences SSet.{u} (l.app n ≫ (p.app n).hom.app c) by rw [hcomp]; exact hq n)
  have hdiag_l : weakEquivalences SSet.{u} (BisimplicialDiagonal.diagonal.map l) :=
    bisimplicialDiagonal_weakEquivalence l hl_we
  have haug_Q : weakEquivalences SSet.{u} (diagAugmentation Q) :=
    bisimplicialAugmentation_weak_of_isCofibrant Q hQ
  have haug_P : weakEquivalences SSet.{u} (((augmentation P).hom).app c) :=
    (weakEquivalences_iff (augmentation P)).1 (augmentation_weakEquivalence_of_isCofibrant P hP) c
  have hsq : diagAugmentation Q ≫ Limits.colimMap l ≫ colimitEvalComparison P c =
      BisimplicialDiagonal.diagonal.map l ≫ ((augmentation P).hom).app c := by
    rw [← Category.assoc, ← diagAugmentation_naturality l, Category.assoc, augmentation_app]
  exact (weakEquivalences SSet.{u}).of_precomp (diagAugmentation Q) _ haug_Q
    (hsq.symm ▸ (weakEquivalences SSet.{u}).comp_mem _ _ hdiag_l haug_P)

/-- **HTT Lemma 5.5.9.15 (geometric commutative square)**: for any projectively cofibrant
replacements `p : P ⟶ F` and `q : Q ⟶ evalDiagram F c` and any lift `l : Q ⟶ evalDiagram P c`
with `l ≫ evalDiagramMap p c = q`, the genuine lifted-colimit comparison
`toKanHomotopyCategory.map (colimMap l ≫ colimitEvalComparison P c) ≫ (derivedEvalIso c).hom.app (strictColimit P)`
intertwines `bisimplicialGammaOf q hQ` with `(derivedEval c).map (gammaOf p hP)`. -/
theorem colimitEvalLift_comp_gammaOf {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫
      (derivedEvalIso c).hom.app (strictColimit P)) ≫
      (derivedEval c).map (gammaOf p hP) =
    bisimplicialGammaOf q hQ ≫ (derivedEvalIso c).hom.app (diagonal.obj F) := by
  let := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (bisimplicialAugmentation_weak_of_isCofibrant Q hQ)
  let eF : toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj (evalDiagram F c)) ⟶
      (derivedEval c).obj ((toStrictHomotopyCategory C).obj (diagonal.obj F)) :=
    (derivedEvalIso c).hom.app (diagonal.obj F)
  let eP : toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj (evalDiagram P c)) ⟶
      (derivedEval c).obj ((toStrictHomotopyCategory C).obj (diagonal.obj P)) :=
    (derivedEvalIso c).hom.app (diagonal.obj P)
  let eColP : toKanHomotopyCategory.obj ((strictColimit P).obj.obj c) ⟶
      (derivedEval c).obj ((toStrictHomotopyCategory C).obj (strictColimit P)) :=
    (derivedEvalIso c).hom.app (strictColimit P)
  change (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫ eColP) ≫
      (derivedEval c).map (gammaOf p hP) =
    bisimplicialGammaOf q hQ ≫ eF
  apply (cancel_epi (toKanHomotopyCategory.map (diagAugmentation Q))).1
  rw [← Category.assoc (toKanHomotopyCategory.map (diagAugmentation Q)) (bisimplicialGammaOf q hQ) eF,
    bisimplicialGammaOf_fac q hQ]
  let augPc : BisimplicialDiagonal.diagonal.obj (evalDiagram P c) ⟶ (strictColimit P).obj.obj c :=
    ((augmentation P).hom).app c
  have hsq : diagAugmentation Q ≫ Limits.colimMap l ≫ colimitEvalComparison P c =
      BisimplicialDiagonal.diagonal.map l ≫ augPc := by
    rw [← Category.assoc, ← diagAugmentation_naturality l, Category.assoc]
    rfl
  calc
    toKanHomotopyCategory.map (diagAugmentation Q) ≫
        (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫ eColP) ≫
        (derivedEval c).map (gammaOf p hP)
      = toKanHomotopyCategory.map (diagAugmentation Q ≫
          Limits.colimMap l ≫ colimitEvalComparison P c) ≫
          eColP ≫ (derivedEval c).map (gammaOf p hP) := by
        rw [← Category.assoc, ← Category.assoc, ← toKanHomotopyCategory.map_comp, Category.assoc]
    _ = toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map l) ≫
          (toKanHomotopyCategory.map augPc ≫ eColP) ≫
          (derivedEval c).map (gammaOf p hP) := by
        rw [hsq, toKanHomotopyCategory.map_comp, Category.assoc, Category.assoc]
    _ = toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map l) ≫
          eP ≫
          (derivedEval c).map ((toStrictHomotopyCategory C).map (augmentation P) ≫ gammaOf p hP) := by
        have hnat : toKanHomotopyCategory.map augPc ≫ eColP =
            eP ≫ (derivedEval c).map ((toStrictHomotopyCategory C).map (augmentation P)) :=
          (derivedEvalIso c).hom.naturality (augmentation P)
        rw [hnat, Category.assoc, (derivedEval c).map_comp]
    _ = toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map l) ≫
          eP ≫
          (derivedEval c).map ((toStrictHomotopyCategory C).map (diagonal.map p)) := by
        rw [gammaOf_fac p hP]
    _ = toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map l) ≫
          toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map (evalDiagramMap p c)) ≫ eF := by
        have hnat : toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map (evalDiagramMap p c)) ≫ eF =
            eP ≫ (derivedEval c).map ((toStrictHomotopyCategory C).map (diagonal.map p)) :=
          (derivedEvalIso c).hom.naturality (diagonal.map p)
        rw [← hnat]
    _ = toKanHomotopyCategory.map (BisimplicialDiagonal.diagonal.map q) ≫ eF := by
        rw [← Category.assoc, ← toKanHomotopyCategory.map_comp,
          ← BisimplicialDiagonal.diagonal.map_comp, hl]

/-- **HTT Lemma 5.5.9.15 (homotopy-category invertibility of the genuine lifted-colimit map)**:
the lifted-colimit comparison `colimMap l ≫ colimitEvalComparison P c`, transferred to
`KanHomotopyCategory` via `derivedEvalIso c`, is an isomorphism. -/
theorem isIso_colimitEvalLift {F P : SimplicialDiagram C} (c : C)
    (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c', simplicialGeometricWeakEquivalences ((p.app n).hom.app c'))
    {Q : BisimplicialDiagonal.Diagram.{u}} (q : Q ⟶ evalDiagram F c)
    (hQ : letI := projectiveKanQuillenModelCategory BisimplicialDiagonal.SmallIndex.{u};
      IsCofibrant ((AsSmall.equiv : SimplexCategoryᵒᵖ ≌ BisimplicialDiagonal.SmallIndex.{u}).congrLeft.functor.obj Q))
    (hq : ∀ n, simplicialGeometricWeakEquivalences (q.app n))
    (l : Q ⟶ evalDiagram P c) (hl : l ≫ evalDiagramMap p c = q) :
    IsIso (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c) ≫
      (derivedEvalIso c).hom.app (strictColimit P)) := by
  have : IsIso (toKanHomotopyCategory.map (Limits.colimMap l ≫ colimitEvalComparison P c)) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (colimitEvalLift_weakEquivalence c p hP hp q hQ hq l hl)
  infer_instance

/-- The canonical comparison morphism in `KanHomotopyCategory` from the homotopy colimit of the
evaluated bisimplicial set `F(c)` to the evaluation at `c` of the homotopy colimit of `F` in
`Diagram C`, characterized by the commutative square of HTT p. 526 with
`BisimplicialDiagonal.gamma (evalDiagram F c)` and `(derivedEval c).map (gamma F)`. -/
def evalHocolimComparison (F : SimplicialDiagram C) (c : C) :
    BisimplicialDiagonal.homotopyColimit (evalDiagram F c) ⟶
      (derivedEval c).obj (homotopyColimit F) :=
  letI := isIso_gamma F
  BisimplicialDiagonal.gamma (evalDiagram F c) ≫
    ((derivedEvalIso c).hom.app (diagonal.obj F) :
      toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj (evalDiagram F c)) ⟶
        (derivedEval c).obj ((toStrictHomotopyCategory C).obj (diagonal.obj F))) ≫
    inv ((derivedEval c).map (gamma F))

set_option backward.isDefEq.respectTransparency false in
/-- **Commutative square of HTT p. 526**: `evalHocolimComparison F c` intertwines the
bisimplicial diagonal comparison `BisimplicialDiagonal.gamma (evalDiagram F c)` with the
evaluation of `gamma F`. -/
theorem evalHocolimComparison_comp_gamma (F : SimplicialDiagram C) (c : C) :
    evalHocolimComparison F c ≫ (derivedEval c).map (gamma F) =
      BisimplicialDiagonal.gamma (evalDiagram F c) ≫
        (derivedEvalIso c).hom.app (diagonal.obj F) := by
  let := isIso_gamma F
  unfold evalHocolimComparison
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 5.5.9.15**: for every object `c : C`, evaluation at `c` preserves homotopy
colimits of simplicial objects in `Diagram C`. -/
theorem isIso_evalHocolimComparison (F : SimplicialDiagram C) (c : C) :
    IsIso (evalHocolimComparison F c) := by
  let := BisimplicialDiagonal.isIso_gamma (evalDiagram F c)
  let := isIso_gamma F
  have h1 : IsIso ((derivedEvalIso c).hom.app (diagonal.obj F)) := inferInstance
  have h2 : IsIso (inv ((derivedEval c).map (gamma F))) := inferInstance
  unfold evalHocolimComparison
  exact IsIso.comp_isIso

/-- Resolution-independent form of **HTT Lemma 5.5.9.15**: for any projectively cofibrant
replacement `p : P ⟶ F` in `SimplicialDiagram C`, the natural comparison from
`BisimplicialDiagonal.homotopyColimit (evalDiagram F c)` to
`(derivedEval c).obj ((toStrictHomotopyCategory C).obj (strictColimit P))` is an isomorphism. -/
def evalHocolimComparisonOf {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    BisimplicialDiagonal.homotopyColimit (evalDiagram F c) ⟶
      (derivedEval c).obj ((toStrictHomotopyCategory C).obj (strictColimit P)) :=
  letI := isIso_gammaOf p hP hp
  BisimplicialDiagonal.gamma (evalDiagram F c) ≫
    ((derivedEvalIso c).hom.app (diagonal.obj F) :
      toKanHomotopyCategory.obj (BisimplicialDiagonal.diagonal.obj (evalDiagram F c)) ⟶
        (derivedEval c).obj ((toStrictHomotopyCategory C).obj (diagonal.obj F))) ≫
    inv ((derivedEval c).map (gammaOf p hP))

set_option backward.isDefEq.respectTransparency false in
theorem evalHocolimComparisonOf_comp_gammaOf {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    evalHocolimComparisonOf p hP hp c ≫ (derivedEval c).map (gammaOf p hP) =
      BisimplicialDiagonal.gamma (evalDiagram F c) ≫
        (derivedEvalIso c).hom.app (diagonal.obj F) := by
  let := isIso_gammaOf p hP hp
  unfold evalHocolimComparisonOf
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem isIso_evalHocolimComparisonOf {F P : SimplicialDiagram C} (p : P ⟶ F)
    (hP : letI := projectiveStrictModelCategory (C := C);
      IsCofibrant (reindexStrict.functor.obj P))
    (hp : ∀ n c, simplicialGeometricWeakEquivalences ((p.app n).hom.app c)) (c : C) :
    IsIso (evalHocolimComparisonOf p hP hp c) := by
  let := BisimplicialDiagonal.isIso_gamma (evalDiagram F c)
  let := isIso_gammaOf p hP hp
  have h1 : IsIso ((derivedEvalIso c).hom.app (diagonal.obj F)) := inferInstance
  have h2 : IsIso (inv ((derivedEval c).map (gammaOf p hP))) := inferInstance
  unfold evalHocolimComparisonOf
  exact IsIso.comp_isIso

end ModelStructures

end

end HigherToposTheory.ProductPreservingSimplicialHocolim
