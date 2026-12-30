module

public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.RelativeNerveMappingSections
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# The enriched colimit of simplicial presheaves

The ordinary colimit–constant adjunction induces an adjunction in the
simplicial enrichment. The hom isomorphism computes on the original
colimit legs in every simplicial degree. This is used for the hypercover
diagram in Hoyois, *Higher Galois Theory*, §5.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial MonoidalClosed

namespace HigherToposTheory.HypercoverColimit

universe u

noncomputable section

variable {J : Type u} [SmallCategory J]

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

private theorem diagramTensor_obj (U : J ⥤ SSet.{u}) (K : SSet.{u}) :
    ((LocalModelStructure.diagramSimplicialTensorCotensor J).tensor.obj U).obj K =
      presheafTensor U K := rfl

/-- The diagram tensor commutes with the chosen site colimit. -/
def colimitTensorIso (U : J ⥤ SSet.{u}) (K : SSet.{u}) :
    colimit (presheafTensor U K) ≅
      colimit U ⊗ K :=
  (preservesColimitIso (tensorRight K) U).symm

/-- The tensor of the chosen colimit unit, with the constant diagram as its target. -/
def tensorColimitUnit (U : J ⥤ SSet.{u}) (K : SSet.{u}) :
    presheafTensor U K ⟶ (Functor.const J).obj (colimit U ⊗ K) :=
  colimConstAdj.unit.app (presheafTensor U K) ≫ (Functor.const J).map (colimitTensorIso U K).hom

theorem tensorColimitUnit_app (U : J ⥤ SSet.{u}) (K : SSet.{u}) (j : J) :
    (tensorColimitUnit U K).app j = (colimConstAdj.unit.app U).app j ▷ K :=
  ι_preservesColimitIso_inv (tensorRight K) U j

/-- Tensor families descend along the chosen colimit, by the ordinary colimit adjunction. -/
def tensorColimitHomEquiv (U : J ⥤ SSet.{u}) (K T : SSet.{u}) :
    (colimit U ⊗ K ⟶ T) ≃ (presheafTensor U K ⟶ (Functor.const J).obj T) :=
  (Iso.homCongr (colimitTensorIso U K).symm (Iso.refl T)).trans (colimConstAdj.homEquiv _ _)

theorem tensorColimitHomEquiv_apply (U : J ⥤ SSet.{u}) (K : SSet.{u}) {T : SSet.{u}}
    (f : colimit U ⊗ K ⟶ T) :
    tensorColimitHomEquiv U K T f = tensorColimitUnit U K ≫ (Functor.const J).map f := by
  apply NatTrans.ext
  funext j
  change colimit.ι (presheafTensor U K) j ≫ ((colimitTensorIso U K).hom ≫ f ≫ 𝟙 T) =
    (colimit.ι (presheafTensor U K) j ≫ (colimitTensorIso U K).hom) ≫ f
  simp [Category.assoc]

/-- The internal hom and the tensor formulation of a simplex in the mapping space. -/
private def homSimplexEquiv (A T : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    ((ihom A).obj T).obj n ≃ (A ⊗ stdSimplex.obj n.unop ⟶ T) :=
  SSet.yonedaEquiv.symm.trans ((ihom.adjunction A).homEquiv _ _).symm

/-- The inverse of the desired comparison, defined by restriction along the colimit unit. -/
def fromColimitMapping (U : J ⥤ SSet.{u}) (T : SSet.{u}) :
    (ihom (colimit U)).obj T ⟶ simplicialPresheafMappingSpace U ((Functor.const J).obj T) where
  app n := TypeCat.ofHom (fun x ↦
    tensorColimitHomEquiv U (stdSimplex.obj n.unop) T (homSimplexEquiv (colimit U) T n x))
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro x
    change tensorColimitHomEquiv U _ T
        (uncurry (SSet.yonedaEquiv.symm (((ihom (colimit U)).obj T).map f x))) =
      presheafTensorMapRight U (stdSimplex.map f.unop) ≫
        tensorColimitHomEquiv U _ T (uncurry (SSet.yonedaEquiv.symm x))
    have yonedaMap := SSet.yonedaEquiv_symm_naturality_left f.unop x
    rw [show f.unop.op = f from rfl] at yonedaMap
    rw [← yonedaMap, uncurry_natural_left, tensorColimitHomEquiv_apply, tensorColimitHomEquiv_apply]
    apply NatTrans.ext
    funext j
    simp only [NatTrans.comp_app, tensorColimitUnit_app, Functor.const_map_app,
      presheafTensorMapRight]
    exact whisker_exchange_assoc (colimit.ι U j) (stdSimplex.map f.unop)
      (uncurry (SSet.yonedaEquiv.symm x))

/-- The actual mapping complex into a constant diagram is the usual simplicial internal hom. -/
def colimitMappingIso (U : J ⥤ SSet.{u}) (T : SSet.{u}) :
    simplicialPresheafMappingSpace U ((Functor.const J).obj T) ≅ (ihom (colimit U)).obj T := by
  letI (n : SimplexCategoryᵒᵖ) : IsIso ((fromColimitMapping U T).app n) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    exact ((homSimplexEquiv (colimit U) T n).trans
      (tensorColimitHomEquiv U (stdSimplex.obj n.unop) T)).bijective
  letI : IsIso (fromColimitMapping U T) := NatIso.isIso_of_isIso_app _
  exact (asIso (fromColimitMapping U T)).symm

/-- Restriction of a simplex is exactly the whiskered chosen colimit injection. -/
theorem colimitMappingIso_inv_app (U : J ⥤ SSet.{u}) (T : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (x : ((ihom (colimit U)).obj T).obj n) (j : J) :
    (((colimitMappingIso U T).inv.app n) x).app j =
      (colimConstAdj.unit.app U).app j ▷ stdSimplex.obj n.unop ≫
        uncurry (SSet.yonedaEquiv.symm x) := by
  change (tensorColimitHomEquiv U _ T (uncurry (SSet.yonedaEquiv.symm x))).app j = _
  rw [tensorColimitHomEquiv_apply, NatTrans.comp_app, tensorColimitUnit_app]
  rfl

/-- The comparison intertwines the actual precomposition with the colimit of a refinement. -/
theorem colimitMappingIso_precomp {U V : J ⥤ SSet.{u}} (r : U ⟶ V) (T : SSet.{u}) :
    (MonoidalClosed.pre (colimMap r)).app T ≫ (colimitMappingIso U T).inv =
      (colimitMappingIso V T).inv ≫
        simplicialPresheafMappingPrecomp ((Functor.const J).obj T) r := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply NatTrans.ext
  funext j
  change (((colimitMappingIso U T).inv.app n)
        (((MonoidalClosed.pre (colimMap r)).app T).app n x)).app j =
      r.app j ▷ stdSimplex.obj n.unop ≫ (((colimitMappingIso V T).inv.app n) x).app j
  have yonedaComp :
      SSet.yonedaEquiv.symm x ≫ (MonoidalClosed.pre (colimMap r)).app T =
        SSet.yonedaEquiv.symm (((MonoidalClosed.pre (colimMap r)).app T).app n x) :=
    SSet.yonedaEquiv_symm_comp x _
  rw [colimitMappingIso_inv_app, colimitMappingIso_inv_app]
  erw [← yonedaComp, MonoidalClosed.uncurry_pre_app]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
  rw [show (colimConstAdj.unit.app U).app j ≫ colimMap r =
    r.app j ≫ (colimConstAdj.unit.app V).app j from ι_colimMap r j]

/-- The comparison is natural in the simplicial coefficient. -/
theorem colimitMappingIso_postcomp (U : J ⥤ SSet.{u}) {T T' : SSet.{u}} (f : T ⟶ T') :
    (ihom (colimit U)).map f ≫ (colimitMappingIso U T').inv =
      (colimitMappingIso U T).inv ≫
        simplicialPresheafMappingPostcomp U ((Functor.const J).map f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply NatTrans.ext
  funext j
  change (((colimitMappingIso U T').inv.app n) (((ihom (colimit U)).map f).app n x)).app j =
      (((colimitMappingIso U T).inv.app n) x).app j ≫ f
  have yonedaComp :
      SSet.yonedaEquiv.symm x ≫ (ihom (colimit U)).map f =
        SSet.yonedaEquiv.symm (((ihom (colimit U)).map f).app n x) :=
    SSet.yonedaEquiv_symm_comp x _
  rw [colimitMappingIso_inv_app, colimitMappingIso_inv_app]
  erw [← yonedaComp, uncurry_natural_right, Category.assoc]
  rfl

/-- On vertices the enriched isomorphism is exactly the chosen ordinary adjunction. -/
theorem colimitMappingIso_inv_vertex (U : J ⥤ SSet.{u}) (T : SSet.{u}) (f : colimit U ⟶ T) :
    (colimitMappingIso U T).inv.app (op ⦋0⦌)
      (SSet.yonedaEquiv (curry (fst (colimit U) (Δ[0] : SSet.{u}) ≫ f))) =
    simplicialPresheafMappingVertexEquiv U ((Functor.const J).obj T)
      (colimConstAdj.homEquiv U T f) := by
  apply NatTrans.ext
  funext j
  rw [colimitMappingIso_inv_app, Equiv.symm_apply_apply, uncurry_curry]
  exact whiskerRight_fst_assoc (colimit.ι U j) (Δ[0] : SSet.{u}) f

private abbrev applySimplex {A T : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (x : ((ihom A).obj T).obj n) : A ⊗ stdSimplex.obj n.unop ⟶ T :=
  uncurry (SSet.yonedaEquiv.symm x)

private theorem applySimplex_comp {A B T : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : ((ihom A).obj B).obj n) (b : ((ihom B).obj T).obj n)
    (m : SimplexCategoryᵒᵖ) (x : A.obj m) (t : (stdSimplex.{u}.obj n.unop).obj m) :
    (applySimplex ((MonoidalClosed.comp A B T).app n (a, b))).app m (x, t) =
      (applySimplex b).app m ((applySimplex a).app m (x, t), t) := by
  have pair : (SSet.yonedaEquiv (X := (ihom A).obj B ⊗ (ihom B).obj T) (n := n.unop)).symm (a, b) =
      lift (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm b) := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    rfl
  have yonedaComp : (SSet.yonedaEquiv (n := n.unop)).symm (a, b) ≫
        MonoidalClosed.comp A B T =
      SSet.yonedaEquiv.symm ((MonoidalClosed.comp A B T).app n (a, b)) :=
    SSet.yonedaEquiv_symm_comp (X := (ihom A).obj B ⊗ (ihom B).obj T)
      (n := n.unop) (a, b) (MonoidalClosed.comp A B T)
  unfold applySimplex
  erw [← yonedaComp, uncurry_natural_left, MonoidalClosed.comp_eq, uncurry_curry,
    compTranspose_eq, pair]
  simp only [uncurry_eq]
  rfl

/-- Colimit sends a simplicial family to the family obtained by descent from its composite
with the chosen colimit unit of the target. -/
def colimitMappingMap (U V : J ⥤ SSet.{u}) :
    simplicialPresheafMappingSpace U V ⟶ (ihom (colimit U)).obj (colimit V) :=
  simplicialPresheafMappingPostcomp U (colimConstAdj.unit.app V) ≫
    (colimitMappingIso U (colimit V)).hom

/-- Constant diagrams carry the original family, with the same value at every object. -/
def constMappingMap (A T : SSet.{u}) :
    (ihom A).obj T ⟶ simplicialPresheafMappingSpace (C := J) ((Functor.const J).obj A) ((Functor.const J).obj T) where
  app n := TypeCat.ofHom fun a ↦
    { app := fun _ ↦ applySimplex a
      naturality := fun _ _ _ ↦ by simp [presheafTensor, MonoidalCategory.id_whiskerRight] }
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro a
    apply NatTrans.ext
    funext j
    change applySimplex (((ihom A).obj T).map f a) =
      A ◁ stdSimplex.map f.unop ≫ applySimplex a
    unfold applySimplex
    have yonedaMap := SSet.yonedaEquiv_symm_naturality_left f.unop a
    rw [show f.unop.op = f from rfl] at yonedaMap
    rw [← yonedaMap, uncurry_natural_left]

private theorem colimitMappingMap_restrict {U V : J ⥤ SSet.{u}} (n : SimplexCategoryᵒᵖ)
    (a : (simplicialPresheafMappingSpace U V).obj n) (j : J) :
    (colimConstAdj.unit.app U).app j ▷ stdSimplex.obj n.unop ≫
        applySimplex ((colimitMappingMap U V).app n a) =
      a.app j ≫ (colimConstAdj.unit.app V).app j := by
  rw [← colimitMappingIso_inv_app]
  have h : colimitMappingMap U V ≫ (colimitMappingIso U (colimit V)).inv =
      simplicialPresheafMappingPostcomp U (colimConstAdj.unit.app V) := by
    simp [colimitMappingMap]
  exact congrArg (fun g : simplicialPresheafMappingSpace U V ⟶
    simplicialPresheafMappingSpace U ((Functor.const J).obj (colimit V)) ↦ (g.app n a).app j) h

/-- Enriched source naturality, with composition of families on the original diagram Homs. -/
theorem colimitMappingIso_enriched_precomp (U V : J ⥤ SSet.{u}) (T : SSet.{u}) :
    (colimitMappingMap U V ⊗ₘ 𝟙 ((ihom (colimit V)).obj T)) ≫
        MonoidalClosed.comp (colimit U) (colimit V) T ≫ (colimitMappingIso U T).inv =
      (𝟙 (simplicialPresheafMappingSpace U V) ⊗ₘ (colimitMappingIso V T).inv) ≫
        (LocalModelStructure.diagramSimplicialEnrichment J).comp U V ((Functor.const J).obj T) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  apply NatTrans.ext
  funext j
  change (((colimitMappingIso U T).inv.app n)
    ((MonoidalClosed.comp (colimit U) (colimit V) T).app n
      ((colimitMappingMap U V).app n a, b))).app j =
    lift (a.app j) (snd (U.obj j) (stdSimplex.obj n.unop)) ≫
      (((colimitMappingIso V T).inv.app n) b).app j
  rw [colimitMappingIso_inv_app, colimitMappingIso_inv_app]
  ext m ⟨x, t⟩
  have hr := congrArg (fun k : U.obj j ⊗ stdSimplex.obj n.unop ⟶ colimit V ↦
    k.app m (x, t)) (colimitMappingMap_restrict n a j)
  change (applySimplex ((colimitMappingMap U V).app n a)).app m
      (((colimConstAdj.unit.app U).app j).app m x, t) =
    ((colimConstAdj.unit.app V).app j).app m ((a.app j).app m (x, t)) at hr
  change (applySimplex ((MonoidalClosed.comp (colimit U) (colimit V) T).app n
      ((colimitMappingMap U V).app n a, b))).app m
        (((colimConstAdj.unit.app U).app j).app m x, t) =
      (applySimplex b).app m
        (((colimConstAdj.unit.app V).app j).app m ((a.app j).app m (x, t)), t)
  rw [applySimplex_comp, hr]

/-- Enriched target naturality, using the constant diagram of the actual coefficient family. -/
theorem colimitMappingIso_enriched_postcomp (U : J ⥤ SSet.{u}) (A T : SSet.{u}) :
    MonoidalClosed.comp (colimit U) A T ≫ (colimitMappingIso U T).inv =
      ((colimitMappingIso U A).inv ⊗ₘ constMappingMap (J := J) A T) ≫
        (LocalModelStructure.diagramSimplicialEnrichment J).comp U ((Functor.const J).obj A)
          ((Functor.const J).obj T) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨a, b⟩
  apply NatTrans.ext
  funext j
  change (((colimitMappingIso U T).inv.app n)
      ((MonoidalClosed.comp (colimit U) A T).app n (a, b))).app j =
    lift ((((colimitMappingIso U A).inv.app n) a).app j)
      (snd (U.obj j) (stdSimplex.obj n.unop)) ≫ applySimplex b
  rw [colimitMappingIso_inv_app, colimitMappingIso_inv_app]
  ext m ⟨x, t⟩
  change (applySimplex ((MonoidalClosed.comp (colimit U) A T).app n (a, b))).app m
      (((colimConstAdj.unit.app U).app j).app m x, t) =
    (applySimplex b).app m
      ((applySimplex a).app m (((colimConstAdj.unit.app U).app j).app m x, t), t)
  rw [applySimplex_comp]

section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

set_option maxHeartbeats 300000

private theorem applySimplex_id (A : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    applySimplex ((MonoidalClosed.id A).app n PUnit.unit) =
      fst A (stdSimplex.obj n.unop) := by
  have h :
      (SSet.yonedaEquiv (X := 𝟙_ SSet.{u}) (n := n.unop)).symm PUnit.unit ≫
          MonoidalClosed.id A =
        SSet.yonedaEquiv.symm ((MonoidalClosed.id A).app n PUnit.unit) :=
    SSet.yonedaEquiv_symm_comp (n := n.unop) PUnit.unit (MonoidalClosed.id A)
  unfold applySimplex
  erw [← h, uncurry_natural_left, MonoidalClosed.id_eq, uncurry_curry]
  rfl

private theorem colimitMappingMap_inverse (U V : J ⥤ SSet.{u}) :
    colimitMappingMap U V ≫ (colimitMappingIso U (colimit V)).inv =
      simplicialPresheafMappingPostcomp U (colimConstAdj.unit.app V) := by
  simp [colimitMappingMap]

/-- The enriched colimit map preserves the identity family. -/
theorem colimitMap_id (U : J ⥤ SSet.{u}) :
    (LocalModelStructure.diagramSimplicialEnrichment J).id U ≫ colimitMappingMap U U =
      MonoidalClosed.id (colimit U) := by
  apply (cancel_mono (colimitMappingIso U (colimit U)).inv).1
  rw [Category.assoc, colimitMappingMap_inverse]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  have hx : x = PUnit.unit := rfl
  subst x
  apply NatTrans.ext
  funext j
  change fst (U.obj j) (stdSimplex.obj n.unop) ≫ (colimConstAdj.unit.app U).app j =
    (((colimitMappingIso U (colimit U)).inv.app n)
      ((MonoidalClosed.id (colimit U)).app n PUnit.unit)).app j
  rw [colimitMappingIso_inv_app]
  let K := stdSimplex.{u}.obj n.unop
  change fst (U.obj j) K ≫ colimit.ι U j =
    colimit.ι U j ▷ K ≫ applySimplex ((MonoidalClosed.id (colimit U)).app n PUnit.unit)
  calc
    _ = colimit.ι U j ▷ K ≫ fst (colimit U) K := (whiskerRight_fst (colimit.ι U j) K).symm
    _ = _ := congrArg (fun k : colimit U ⊗ K ⟶ colimit U ↦ colimit.ι U j ▷ K ≫ k)
      (applySimplex_id (colimit U) n).symm

/-- The enriched colimit map preserves composition of families. -/
theorem colimitMap_comp (U V W : J ⥤ SSet.{u}) :
    (LocalModelStructure.diagramSimplicialEnrichment J).comp U V W ≫ colimitMappingMap U W =
      (colimitMappingMap U V ⊗ₘ colimitMappingMap V W) ≫
        MonoidalClosed.comp (colimit U) (colimit V) (colimit W) := by
  apply (cancel_mono (colimitMappingIso U (colimit W)).inv).1
  rw [Category.assoc, colimitMappingMap_inverse, Category.assoc]
  have h :
      (colimitMappingMap U V ⊗ₘ colimitMappingMap V W) =
        (𝟙 (simplicialPresheafMappingSpace U V) ⊗ₘ colimitMappingMap V W) ≫
          (colimitMappingMap U V ⊗ₘ 𝟙 ((ihom (colimit V)).obj (colimit W))) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  rw [h, Category.assoc, colimitMappingIso_enriched_precomp, ← Category.assoc,
    tensorHom_comp_tensorHom, Category.id_comp, colimitMappingMap_inverse]
  rfl

/-- The simplicially enriched functor lifting the ordinary site colimit. -/
@[expose] def enrichedColimit : EnrichedFunctor SSet.{u} (J ⥤ SSet.{u}) SSet.{u} where
  obj U := colimit U
  map := colimitMappingMap
  map_id U := colimitMap_id U
  map_comp U V W := by
    rw [enrichedCategorySelf_comp]
    exact colimitMap_comp U V W

/-- The simplicially enriched constant-diagram functor. -/
def enrichedConst : EnrichedFunctor SSet.{u} SSet.{u} (J ⥤ SSet.{u}) where
  obj A := (Functor.const J).obj A
  map := constMappingMap
  map_id A := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    apply NatTrans.ext
    funext j
    exact applySimplex_id A n
  map_comp A B T := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply NatTrans.ext
    funext j
    change applySimplex ((MonoidalClosed.comp A B T).app n (a, b)) =
      lift (applySimplex a) (snd A (stdSimplex.obj n.unop)) ≫ applySimplex b
    ext m ⟨x, t⟩
    exact applySimplex_comp a b m x t

/-- The actual enriched adjunction with its ordinary colimit and constant objects. -/
def enrichedColimitConstAdj :
    SplitUniverseQuillen.EnrichedAdjunction (enrichedColimit (J := J)) enrichedConst := by
  refine SplitUniverseQuillen.EnrichedAdjunction.ofHomIso (fun U T ↦ colimitMappingIso U T) ?_ ?_
  · intro U V T
    change (colimitMappingMap U V ⊗ₘ (colimitMappingIso V T).hom) ≫
        MonoidalClosed.comp (colimit U) (colimit V) T =
      (LocalModelStructure.diagramSimplicialEnrichment J).comp U V ((Functor.const J).obj T) ≫
        (colimitMappingIso U T).hom
    have h := colimitMappingIso_enriched_precomp U V T
    have hc := congrArg (fun w ↦
      (𝟙 (simplicialPresheafMappingSpace U V) ⊗ₘ (colimitMappingIso V T).hom) ≫
        w ≫ (colimitMappingIso U T).hom) h
    simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id, id_tensorHom_id] using hc
  · intro U A T
    rw [← tensorHom_id, ← id_tensorHom]
    change ((colimitMappingIso U A).hom ⊗ₘ 𝟙 ((ihom A).obj T)) ≫ MonoidalClosed.comp (colimit U) A T =
      (𝟙 (simplicialPresheafMappingSpace U ((Functor.const J).obj A)) ⊗ₘ constMappingMap A T) ≫
        (LocalModelStructure.diagramSimplicialEnrichment J).comp U ((Functor.const J).obj A)
          ((Functor.const J).obj T) ≫ (colimitMappingIso U T).hom
    have h := colimitMappingIso_enriched_postcomp U A T
    have hc := congrArg (fun w ↦
      ((colimitMappingIso U A).hom ⊗ₘ 𝟙 ((ihom A).obj T)) ≫ w ≫ (colimitMappingIso U T).hom) h
    simpa only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id, Iso.hom_inv_id, Iso.inv_hom_id] using hc

end

end

end HigherToposTheory.HypercoverColimit
