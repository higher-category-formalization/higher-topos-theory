module

public import HigherToposTheory.Chapter6.SemiSimplexCofinality
public import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Adjunction.Comma
import all HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated

/-!
# Coskeletality and semisimplicial restriction

[HTT Lemma 6.5.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=695)
(April 2017, printed p. 677). The comparison of truncated right comma
categories uses the image of each of the original simplex maps.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped CategoryTheory.Prod CategoryTheory.Join Simplicial

universe u

namespace HigherToposTheory

namespace SemiSimplexCoskeletal

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- The full subcategory of semisimplices of degree at most `n`. -/
abbrev SemiTruncated (n : ℕ) :=
  (show ObjectProperty SemiSimplexCategory from fun a ↦ a.len ≤ n).FullSubcategory

/-- The inclusion of the degree-bounded semisimplices. -/
abbrev semiTruncatedInclusion (n : ℕ) : SemiTruncated n ⥤ SemiSimplexCategory :=
  ObjectProperty.ι _

/-- Include the truncated semisimplices as the same truncated simplices. -/
def toTruncated (n : ℕ) : SemiTruncated n ⥤ SimplexCategory.Truncated n where
  obj x := ⟨SemiSimplexCategory.toSimplexCategory.obj x.obj, x.property⟩
  map f := ObjectProperty.homMk (SemiSimplexCategory.toSimplexCategory.map f.hom)
  map_id x := by
    apply ObjectProperty.hom_ext
    change SemiSimplexCategory.toSimplexCategory.map (𝟙 x.obj) = _
    exact SemiSimplexCategory.toSimplexCategory.map_id _
  map_comp f g := by
    apply ObjectProperty.hom_ext
    change SemiSimplexCategory.toSimplexCategory.map (f.hom ≫ g.hom) = _
    exact SemiSimplexCategory.toSimplexCategory.map_comp _ _

/-- Simplices of degree at most `n` over the original simplex `[m]`. -/
abbrev SimplexSlice (n m : ℕ) :=
  CostructuredArrow (SimplexCategory.Truncated.inclusion n) (⦋m⦌ : SimplexCategory)

/-- Injective simplices of degree at most `n` over `[m]`. -/
abbrev SemiSlice (n m : ℕ) :=
  CostructuredArrow (semiTruncatedInclusion n) (⦋m⦌ₛ : SemiSimplexCategory)

/-- The actual functor of ordinary slices keeps each ordinal map into `[m]`. -/
def sliceComparison (n m : ℕ) : SemiSlice n m ⥤ SimplexSlice n m where
  obj x := CostructuredArrow.mk (Y := (toTruncated n).obj x.left) (by
    change SemiSimplexCategory.toSimplexCategory.obj ((semiTruncatedInclusion n).obj x.left) ⟶
      SemiSimplexCategory.toSimplexCategory.obj ⦋m⦌ₛ
    exact SemiSimplexCategory.toSimplexCategory.map x.hom)
  map f := CostructuredArrow.homMk ((toTruncated n).map f.left) (by
    change SemiSimplexCategory.toSimplexCategory.map ((semiTruncatedInclusion n).map f.left) ≫
      SemiSimplexCategory.toSimplexCategory.map _ = SemiSimplexCategory.toSimplexCategory.map _
    rw [← Functor.map_comp, CostructuredArrow.w])
  map_id x := by
    apply CostructuredArrow.ext
    exact (toTruncated n).map_id _
  map_comp f g := by
    apply CostructuredArrow.ext
    exact (toTruncated n).map_comp _ _

/-- An original simplex map has an injective image with no larger degree. -/
def imageSimplex {n m : ℕ} (a : SimplexSlice n m) : SemiSlice n m :=
  let x : SemiTruncated n := ⟨⦋(image a.hom).len⦌ₛ,
    (SimplexCategory.len_le_of_epi (factorThruImage a.hom)).trans a.left.property⟩
  CostructuredArrow.mk (Y := x) (by
    exact SemiSimplexCategory.homOfMono
      (n := ⦋(image a.hom).len⦌ₛ) (m := ⦋m⦌ₛ) (image.ι a.hom))

/-- The quotient onto the actual image is a morphism over `[m]`. -/
def toImageSimplex {n m : ℕ} (a : SimplexSlice n m) :
    StructuredArrow a (sliceComparison n m) := by
  let e : a.left ⟶ ((sliceComparison n m).obj (imageSimplex a)).left :=
    ObjectProperty.homMk (show a.left.obj ⟶ image a.hom from factorThruImage a.hom)
  refine StructuredArrow.mk (Y := imageSimplex a) (CostructuredArrow.homMk e ?_)
  change factorThruImage a.hom ≫ SemiSimplexCategory.toSimplexCategory.map
    (SemiSimplexCategory.homOfMono (n := ⦋(image a.hom).len⦌ₛ) (m := ⦋m⦌ₛ) (image.ι a.hom)) = a.hom
  rw [SemiSimplexCategory.toSimplexCategory_map_homOfMono, image.fac]

private def imageFactorisation {n m : ℕ} {a : SimplexSlice n m}
    (z : StructuredArrow a (sliceComparison n m)) : MonoFactorisation a.hom where
  I := SemiSimplexCategory.toSimplexCategory.obj z.right.left.obj
  m := SemiSimplexCategory.toSimplexCategory.map z.right.hom
  e := by exact z.hom.left.hom
  fac := CostructuredArrow.w z.hom

private def imageToFactor {n m : ℕ} {a : SimplexSlice n m}
    (z : StructuredArrow a (sliceComparison n m)) : toImageSimplex a ⟶ z := by
  let f := imageFactorisation z
  let g : (imageSimplex a).left ⟶ z.right.left :=
    ObjectProperty.homMk (SemiSimplexCategory.homOfMono (image.lift f))
  have hg : (semiTruncatedInclusion n).map g ≫ z.right.hom = (imageSimplex a).hom := by
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    rw [CategoryTheory.Functor.map_comp]
    change SemiSimplexCategory.toSimplexCategory.map
      (SemiSimplexCategory.homOfMono (n := ⦋(image a.hom).len⦌ₛ) (m := z.right.left.obj) (image.lift f)) ≫
      SemiSimplexCategory.toSimplexCategory.map z.right.hom =
      SemiSimplexCategory.toSimplexCategory.map
        (SemiSimplexCategory.homOfMono (n := ⦋(image a.hom).len⦌ₛ) (m := ⦋m⦌ₛ) (image.ι a.hom))
    rw [SemiSimplexCategory.toSimplexCategory_map_homOfMono,
      SemiSimplexCategory.toSimplexCategory_map_homOfMono]
    exact image.lift_fac f
  refine StructuredArrow.homMk (CostructuredArrow.homMk g hg) ?_
  apply CostructuredArrow.ext
  apply ObjectProperty.hom_ext
  change factorThruImage a.hom ≫ SemiSimplexCategory.toSimplexCategory.map
    (SemiSimplexCategory.homOfMono (n := ⦋(image a.hom).len⦌ₛ) (m := z.right.left.obj) (image.lift f)) =
    z.hom.left.hom
  rw [SemiSimplexCategory.toSimplexCategory_map_homOfMono]
  exact image.fac_lift f

/-- The image factorization is initial among factorizations through an
injective simplex of degree at most `n`. -/
private def isInitial_toImageSimplex {n m : ℕ} (a : SimplexSlice n m) :
    IsInitial (toImageSimplex a) :=
  IsInitial.ofUniqueHom imageToFactor (fun z f ↦ by
    apply StructuredArrow.ext
    apply CostructuredArrow.ext
    apply ObjectProperty.hom_ext
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    apply (cancel_mono (SemiSimplexCategory.toSimplexCategory.map z.right.hom)).1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (SemiSimplexCategory.toSimplexCategory.map)
      ((CostructuredArrow.w f.right).trans (CostructuredArrow.w (imageToFactor z).right).symm))

/-- Cofinality of the actual truncated semisimplex comparison over `[m]`. -/
theorem isCofinal_nerveMap_sliceComparison (n m : ℕ) :
    IsCofinal (nerveMap (sliceComparison n m)) :=
  (isCofinal_nerveMap_iff _).2 fun a ↦ isWeaklyContractible_nerve_of_isInitial (isInitial_toImageSimplex a)


/-- Raise the objects and arrows of an ordinary indexing functor. -/
abbrev raisedFunctor {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) :
    AsSmall.{u} A ⥤ AsSmall.{u} B := AsSmall.down ⋙ F ⋙ AsSmall.up

/-- Ordinary Quillen A for the same comparison in the ambient universe. -/
theorem isCofinal_nerveMap_raisedSliceComparison (n m : ℕ) :
    IsCofinal (nerveMap (raisedFunctor.{u} (sliceComparison n m))) := by
  apply (isCofinal_nerveMap_iff _).2
  rintro ⟨a⟩
  let F := sliceComparison n m
  let down : AsSmall.{u} (SemiSlice n m) ⥤ SemiSlice n m := AsSmall.down
  let up : SimplexSlice n m ⥤ AsSmall.{u} (SimplexSlice n m) := AsSmall.up
  let : down.IsEquivalence := (AsSmall.equiv (C := SemiSlice n m)).isEquivalence_inverse
  let : up.IsEquivalence := (AsSmall.equiv (C := SimplexSlice n m)).isEquivalence_functor
  let e := (StructuredArrow.post a F up).asEquivalence.trans
    ((StructuredArrow.pre (up.obj a) down (F ⋙ up)).asEquivalence.symm)
  exact isWeaklyContractible_nerve_of_isInitial
    ((isInitial_toImageSimplex a).isInitialObj e.functor _)

private abbrev Point : Type u := Discrete PUnit.{u + 1}

private abbrev pt : Point.{u} := ⟨PUnit.unit⟩

abbrev rightSlice {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :=
  (AsSmall.{u} (CostructuredArrow F d))ᵒᵖ

/-- Evaluate the diagram of arrows into the selected simplex, after taking
opposites. -/
def rightSliceDiagram {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :
    rightSlice.{u} F d ⥤ (AsSmall.{u} B)ᵒᵖ :=
  (AsSmall.down ⋙ CostructuredArrow.proj F d ⋙ F ⋙ AsSmall.up).op

private def rightSliceConeFunctor {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (d : B) : Join Point.{u} (rightSlice.{u} F d) ⥤ (AsSmall.{u} B)ᵒᵖ :=
  Join.mkFunctor ((CategoryTheory.Functor.const _).obj (op ⟨d⟩)) (rightSliceDiagram F d)
    { app := fun z ↦ (AsSmall.up.map (AsSmall.down.obj z.2.unop).hom).op
      naturality := by
        rintro ⟨_, x⟩ ⟨_, y⟩ ⟨_, f⟩
        change 𝟙 (op (AsSmall.up.obj d : AsSmall.{u} B)) ≫ (AsSmall.up.map (AsSmall.down.obj y.unop).hom).op =
          (AsSmall.up.map (AsSmall.down.obj x.unop).hom).op ≫
            (AsSmall.up.map (F.map (AsSmall.down.map f.unop).left)).op
        rw [Category.id_comp, ← CategoryTheory.op_comp, ← CategoryTheory.Functor.map_comp, CostructuredArrow.w] }

private def joinNerveDiagram {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : Join Point.{u} A ⥤ B) : simplicialLeftCone (nerve A) ⟶ nerve B :=
  simplicialJoinBifunctor.map (SSet.const (nerveVertex pt) ×ₘ 𝟙 _) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} A).inv ≫ nerveMap F

private theorem joinNerveDiagram_precomp {A B C : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : Join Point.{u} B ⥤ C) (j : A ⥤ B) :
    joinNerveDiagram (Join.mapPair (𝟭 Point.{u}) j ⋙ F) =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap j) ≫ joinNerveDiagram F := by
  let a := LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} A
  let b := LeanFormalizations.Quasicategories.nerveJoinIso Point.{u} B
  have h := LeanFormalizations.Quasicategories.nerveJoinIso_naturality (𝟭 Point.{u}) j
  have h' : a.inv ≫ nerveMap (Join.mapPair (𝟭 Point.{u}) j) =
      simplicialJoinBifunctor.map (𝟙 (nerve Point.{u}) ×ₘ nerveMap j) ≫ b.inv := by
    apply (cancel_epi a.hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc]
    change _ = (a.hom ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (nerveMap (𝟭 Point.{u}) ×ₘ nerveMap j)) ≫ b.inv
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  dsimp only [joinNerveDiagram]
  have hn : nerveMap (Join.mapPair (𝟭 Point.{u}) j ⋙ F) =
      nerveMap (Join.mapPair (𝟭 Point.{u}) j) ≫ nerveMap F := rfl
  have hp : (SSet.const (nerveVertex pt) ×ₘ 𝟙 (nerve A)) ≫
      (𝟙 (nerve Point.{u}) ×ₘ nerveMap j) =
      (𝟙 (Δ[0] : SSet.{u}) ×ₘ nerveMap j) ≫ (SSet.const (nerveVertex pt) ×ₘ 𝟙 (nerve B))
      := Prod.ext (Category.comp_id _ |>.trans (Category.id_comp _).symm)
        (Category.id_comp _ |>.trans (Category.comp_id _).symm)
  rw [hn, ← Category.assoc a.inv, h']
  have hm := congrArg (fun k ↦ simplicialJoinBifunctor.map k ≫ b.inv ≫ nerveMap F) hp
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at hm
  exact hm

private theorem joinNerveDiagram_postcomp {A B C : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (F : Join Point.{u} A ⥤ B) (j : B ⥤ C) :
    joinNerveDiagram (F ⋙ j) = joinNerveDiagram F ≫ nerveMap j := by
  dsimp only [joinNerveDiagram]
  have h : nerveMap (F ⋙ j) = nerveMap F ≫ nerveMap j := rfl
  simp only [h, Category.assoc]

/-- The actual ambient comma cone. The legs before applying the original
diagram are the opposites of the given simplex maps into the selected
simplex. -/
@[no_expose] def rightSliceCone {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :
    simplicialLeftCone (nerve (rightSlice.{u} F d)) ⟶ nerve (AsSmall.{u} B)ᵒᵖ :=
  joinNerveDiagram (rightSliceConeFunctor F d)

abbrev ambientObject {B : Type} [SmallCategory B] (d : B) :
    (AsSmall.{u} B)ᵒᵖ := op (AsSmall.up.obj d)

private def toStructuredArrow {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (d : B) :
    rightSlice.{u} F d ⥤ StructuredArrow (ambientObject.{u} d) (raisedFunctor F).op where
  obj x := StructuredArrow.mk
    (Y := ambientObject (AsSmall.down.obj x.unop).left)
    (AsSmall.up.map (AsSmall.down.obj x.unop).hom).op
  map {x y} f := StructuredArrow.homMk (AsSmall.up.map (AsSmall.down.map f.unop).left).op (by
    apply Quiver.Hom.unop_inj
    rw [CategoryTheory.unop_comp]
    change AsSmall.up.map (F.map (AsSmall.down.map f.unop).left) ≫
        AsSmall.up.map (AsSmall.down.obj x.unop).hom =
      AsSmall.up.map (AsSmall.down.obj y.unop).hom
    rw [← CategoryTheory.Functor.map_comp, CostructuredArrow.w])
  map_id x := by
    apply StructuredArrow.ext
    rfl
  map_comp f g := by
    apply StructuredArrow.ext
    rfl

private instance isEquivalence_toStructuredArrow {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (d : B) : (toStructuredArrow.{u} F d).IsEquivalence := by
  let first : AsSmall.{u} (CostructuredArrow F d) ⥤ CostructuredArrow F d := AsSmall.down
  let down : AsSmall.{u} A ⥤ A := AsSmall.down
  let up : B ⥤ AsSmall.{u} B := AsSmall.up
  let : first.IsEquivalence :=
    (AsSmall.equiv (C := CostructuredArrow F d)).isEquivalence_inverse
  let : down.IsEquivalence := (AsSmall.equiv (C := A)).isEquivalence_inverse
  let : up.IsEquivalence := (AsSmall.equiv (C := B)).isEquivalence_functor
  let : down.op.IsEquivalence := inferInstance
  let : up.op.IsEquivalence := inferInstance
  let : first.op.IsEquivalence := inferInstance
  let P := StructuredArrow.pre (ambientObject.{u} d) down.op (F.op ⋙ up.op)
  let : P.IsEquivalence := by dsimp only [P]; infer_instance
  let Q := StructuredArrow.post (op d) F.op up.op
  let : Q.IsEquivalence := StructuredArrow.isEquivalence_post _ _ _
  let e := first.op.asEquivalence.trans ((costructuredArrowOpEquivalence F d).trans Q.asEquivalence)
  have h : toStructuredArrow F d ⋙ P = e.functor := by
    exact CategoryTheory.Functor.hext (fun _ ↦ rfl) (fun _ _ _ ↦ HEq.rfl)
  let : (toStructuredArrow F d ⋙ P).IsEquivalence := h.symm ▸ e.isEquivalence_functor
  exact CategoryTheory.Functor.isEquivalence_of_comp_right (toStructuredArrow F d) P

/-- The simplicial comma shape obtained by pulling the actual undercategory
projection back along the original opposite index functor. -/
abbrev simplicialRightComma {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :
    SSet.{u} :=
  pullback (nerveMap (raisedFunctor F).op)
    (simplicialUndercategoryProjection (SSet.const (nerveVertex (ambientObject.{u} d)) :
      Δ[0] ⟶ nerve (AsSmall.{u} B)ᵒᵖ))

/-- The canonical evaluation on the actual simplicial comma cone. -/
@[no_expose] def simplicialRightCommaCone {A B : Type} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :
    simplicialLeftCone (simplicialRightComma.{u} F d) ⟶ nerve (AsSmall.{u} B)ᵒᵖ :=
  (simplicialUndercategoryHomEquiv
    (SSet.const (nerveVertex (ambientObject.{u} d)) : Δ[0] ⟶ nerve (AsSmall.{u} B)ᵒᵖ)
    (simplicialRightComma F d) (pullback.snd _ _)).val

private abbrev toSimplicialRightComma {A B : Type} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (d : B) : nerve (rightSlice.{u} F d) ⟶ simplicialRightComma.{u} F d :=
  nerveMap (toStructuredArrow F d) ≫
    (nerveStructuredArrowIso (raisedFunctor F).op (ambientObject d)).hom

private theorem rightSliceCone_eq_restrict {A B : Type}
    [SmallCategory A] [SmallCategory B] (F : A ⥤ B) (d : B) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ toSimplicialRightComma.{u} F d) ≫
      simplicialRightCommaCone F d = rightSliceCone F d := by
  have h : Join.mapPair (𝟭 Point.{u}) (toStructuredArrow F d) ⋙
      NerveStructuredArrow.coneFunctor (raisedFunctor F).op (ambientObject d) =
      rightSliceConeFunctor F d := by
    refine CategoryTheory.Functor.hext (by rintro (x | x) <;> rfl) ?_
    rintro (x | x) (y | y) f
    · rfl
    · rfl
    · exact PEmpty.elim f
    · rfl
  have hJoin : joinNerveDiagram
      (NerveStructuredArrow.coneFunctor (raisedFunctor F).op (ambientObject d)) =
      NerveStructuredArrow.joinMap (raisedFunctor F).op (ambientObject d) := rfl
  have hEval :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
        (nerveStructuredArrowIso (raisedFunctor F).op (ambientObject d)).hom) ≫
        simplicialRightCommaCone F d =
      NerveStructuredArrow.joinMap (raisedFunctor F).op (ambientObject d) := by
    rw [simplicialRightCommaCone, ← simplicialUndercategoryHomEquiv_naturality]
    change (simplicialUndercategoryHomEquiv _ _
      (nerveStructuredArrowToPullback (raisedFunctor.{u} F).op (ambientObject.{u} d) ≫
        pullback.snd _ _)).val = _
    rw [nerveStructuredArrowToPullback, pullback.lift_snd, NerveStructuredArrow.toUndercategory,
      Equiv.apply_symm_apply]
  have hm := (joinNerveDiagram_precomp
    (NerveStructuredArrow.coneFunctor (raisedFunctor F).op (ambientObject d))
    (toStructuredArrow.{u} F d))
  rw [h, hJoin] at hm
  rw [rightSliceCone, hm, ← hEval, toSimplicialRightComma, ← Category.assoc,
    ← CategoryTheory.Functor.map_comp, prod_comp]
  rfl

/-- The nerves of the actual opposite simplex and semisimplex categories. -/
abbrev SimplexIndex : SSet.{u} := nerve (AsSmall.{u} SimplexCategory)ᵒᵖ
abbrev SemiSimplexIndex : SSet.{u} := nerve (AsSmall.{u} SemiSimplexCategory)ᵒᵖ

/-- Restriction of the original simplicial object along the actual opposite
semisimplex inclusion. -/
def semiSimplexInclusion : SemiSimplexIndex.{u} ⟶ SimplexIndex.{u} :=
  nerveMap (raisedFunctor.{u} SemiSimplexCategory.toSimplexCategory).op

/-- Pointwise right Kan extension along the given ordinary index inclusion.
The test uses the actual right comma cones with their supplied family of legs. -/
def IsRightKanFrom {A B : Type} [SmallCategory A] [SmallCategory B] {X : SSet.{u}}
    (F : A ⥤ B) (U : nerve (AsSmall.{u} B)ᵒᵖ ⟶ X) : Prop :=
  ∀ b : B, IsLimitDiagram (simplicialRightCommaCone F b ≫ U)

/-- A simplicial object is coskeletal when it is the pointwise right Kan
extension from its degree-bounded simplex diagram. -/
abbrev IsCoskeletal {X : SSet.{u}} (n : ℕ) (U : SimplexIndex.{u} ⟶ X) : Prop :=
  IsRightKanFrom (SimplexCategory.Truncated.inclusion n) U

/-- The analogous predicate for a semisimplicial object on the actual
degree-bounded semisimplex category. -/
abbrev IsSemiCoskeletal {X : SSet.{u}} (n : ℕ) (U : SemiSimplexIndex.{u} ⟶ X) : Prop :=
  IsRightKanFrom (semiTruncatedInclusion n) U


/-- The comparison of the actual right comma indexing nerves at `[m]`. -/
abbrev rightSliceComparison (n m : ℕ) :=
  nerveMap (raisedFunctor.{u} (sliceComparison n m)).op

private theorem rightSliceConeFunctor_comparison (n m : ℕ) :
    Join.mapPair (𝟭 Point.{u}) (raisedFunctor.{u} (sliceComparison n m)).op ⋙
        rightSliceConeFunctor (SimplexCategory.Truncated.inclusion n) ⦋m⦌ =
      rightSliceConeFunctor (semiTruncatedInclusion n) ⦋m⦌ₛ ⋙
        (raisedFunctor.{u} SemiSimplexCategory.toSimplexCategory).op := by
  refine CategoryTheory.Functor.hext (by rintro (x | x) <;> rfl) ?_
  rintro (x | x) (y | y) f
  · rfl
  · rfl
  · exact PEmpty.elim f
  · rfl

/-- The original semisimplicial cone is the restriction of the original
simplicial cone along the map of right comma nerves. -/
theorem rightSliceCone_comparison (n m : ℕ) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ rightSliceComparison.{u} n m) ≫
        rightSliceCone (SimplexCategory.Truncated.inclusion n) ⦋m⦌ =
      rightSliceCone (semiTruncatedInclusion n) ⦋m⦌ₛ ≫ semiSimplexInclusion := by
  rw [rightSliceCone, rightSliceCone, semiSimplexInclusion, ← joinNerveDiagram_precomp,
    ← joinNerveDiagram_postcomp, rightSliceConeFunctor_comparison]

private theorem isCofinal_op_nerveMap {A B : Type u} [SmallCategory A] [SmallCategory B]
    (F : A ⥤ B) (h : IsCofinal (nerveMap F)) :
    IsCofinal (opFunctor.map (nerveMap F.op)) := by
  let a := (opFunctor.mapIso (nerveOpIso A)) ≪≫ opFunctorCompOpFunctorIso.app (nerve A)
  let b := (opFunctor.mapIso (nerveOpIso B)) ≪≫ opFunctorCompOpFunctorIso.app (nerve B)
  have hSquare : opFunctor.map (nerveMap F.op) ≫ b.hom = a.hom ≫ nerveMap F := by
    dsimp only [a, b, Iso.trans_hom, Functor.mapIso_hom]
    rw [← Category.assoc, ← Functor.map_comp, nerveMap_op_comp_nerveOpIso_hom,
      Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (opFunctor.map (nerveOpIso A).hom ≫ ·)
      (opFunctorCompOpFunctorIso.hom.naturality (nerveMap F))
  apply (isCofinal_comp_iff_of_isCategoricalEquivalence _ (.of_isIso b.hom)).1
  rw [hSquare]
  exact (isCofinal_of_isIso a.hom).comp h

private theorem oppositeLimitConeDiagram_restrict {A B X : SSet.{u}} (j : A ⟶ B)
    (q : simplicialLeftCone B ⟶ X) :
    oppositeLimitConeDiagram
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) ≫ q) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q := by
  have h : (simplicialLeftConeOpIso A).inv ≫
        opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) =
      simplicialJoinBifunctor.map (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialLeftConeOpIso B).inv := by
    apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso
      (Δ[0] : SSet.{u}) B).hom).1
    simp only [simplicialLeftConeOpIso, Iso.trans_inv, Functor.mapIso_inv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
    have hNat := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) j
    rw [opFunctor.map_id] at hNat
    have hNat' := hNat
    change opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j)) ≫ _ = _ at hNat'
    rw [hNat', Iso.inv_hom_id_assoc]
    have hp : ((Iso.refl A.op).prod (stdSimplex.opIso ⦋0⦌)).inv ≫
        (opFunctor.map j ×ₘ 𝟙 ((Δ[0] : SSet.{u}).op)) =
      (opFunctor.map j ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        ((Iso.refl B.op).prod (stdSimplex.opIso ⦋0⦌)).inv :=
        Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm)
    have hm := congrArg simplicialJoinBifunctor.map hp
    simp only [Functor.map_comp] at hm
    exact hm
  simp only [oppositeLimitConeDiagram, Functor.map_comp, ← Category.assoc, h]

private theorem isLimitDiagram_rightSliceCone_iff {X : SSet.{u}} [X.Quasicategory] (n m : ℕ)
    (U : SimplexIndex.{u} ⟶ X) :
    IsLimitDiagram (rightSliceCone (SimplexCategory.Truncated.inclusion n) ⦋m⦌ ≫ U) ↔
      IsLimitDiagram (rightSliceCone (semiTruncatedInclusion n) ⦋m⦌ₛ ≫ (semiSimplexInclusion ≫ U)) := by
  let : X.op.Quasicategory := quasicategory_op
  have h := isCofinal_op_nerveMap (raisedFunctor.{u} (sliceComparison n m))
    (isCofinal_nerveMap_raisedSliceComparison n m)
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    isLimitDiagram_iff_isColimitDiagram_opposite]
  rw [← Category.assoc, ← rightSliceCone_comparison, Category.assoc, oppositeLimitConeDiagram_restrict]
  exact isColimitDiagram_restrict_iff h _

private theorem isCofinal_op_nerveMap_of_isEquivalence {A B : Type u}
    [SmallCategory A] [SmallCategory B] (E : A ⥤ B) [E.IsEquivalence] :
    IsCofinal (opFunctor.map (nerveMap E)) := by
  apply (isCofinal_comp_iff (isCofinal_of_isIso (nerveOpIso A).hom) _).1
  rw [← nerveMap_op_comp_nerveOpIso_hom]
  refine ((isCofinal_nerveMap_iff _).2 fun b ↦ ?_).comp (isCofinal_of_isIso (nerveOpIso B).hom)
  exact isWeaklyContractible_nerve_of_isInitial
    (mkInitialOfLeftAdjoint _ E.op.asEquivalence.symm.toAdjunction b)

/-- Right Kan extension can be tested on the ordinary opposite comma
categories, with the original simplicial comma evaluations as the canonical cones. -/
theorem isRightKanFrom_iff_rightSlice {A B : Type} [SmallCategory A] [SmallCategory B]
    {X : SSet.{u}} [X.Quasicategory] (F : A ⥤ B) (U : nerve (AsSmall.{u} B)ᵒᵖ ⟶ X) :
    IsRightKanFrom F U ↔ ∀ b : B, IsLimitDiagram (rightSliceCone F b ≫ U) := by
  let : X.op.Quasicategory := quasicategory_op
  apply forall_congr'
  intro b
  let e := nerveStructuredArrowIso (raisedFunctor.{u} F).op (ambientObject.{u} b)
  have h : IsCofinal (opFunctor.map (toSimplicialRightComma.{u} F b)) := by
    change IsCofinal (opFunctor.map (nerveMap (toStructuredArrow F b) ≫ e.hom))
    rw [CategoryTheory.Functor.map_comp]
    exact (isCofinal_op_nerveMap_of_isEquivalence (toStructuredArrow F b)).comp
      (isCofinal_of_isIso ((opFunctor.mapIso e).hom))
  have hc := rightSliceCone_eq_restrict.{u} F b
  rw [← hc, isLimitDiagram_iff_isColimitDiagram_opposite,
    isLimitDiagram_iff_isColimitDiagram_opposite, Category.assoc,
    oppositeLimitConeDiagram_restrict]
  exact isColimitDiagram_restrict_iff h _

/-- **HTT Lemma 6.5.3.8.** For the original simplicial object in an arbitrary
quasicategory, the pointwise right Kan extension criterion at degree `n`
is equivalent to that of its actual semisimplicial restriction. -/
theorem isCoskeletal_iff_isSemiCoskeletal {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (U : SimplexIndex.{u} ⟶ X) :
    IsCoskeletal n U ↔ IsSemiCoskeletal n (semiSimplexInclusion ≫ U) := by
  change IsRightKanFrom _ U ↔ IsRightKanFrom _ (semiSimplexInclusion ≫ U)
  rw [isRightKanFrom_iff_rightSlice, isRightKanFrom_iff_rightSlice]
  constructor
  · intro h m
    cases m with
    | mk m => exact (isLimitDiagram_rightSliceCone_iff n m U).1 (h ⦋m⦌)
  · intro h m
    cases m with
    | mk m => exact (isLimitDiagram_rightSliceCone_iff n m U).2 (h ⦋m⦌ₛ)

end

end SemiSimplexCoskeletal

end HigherToposTheory
