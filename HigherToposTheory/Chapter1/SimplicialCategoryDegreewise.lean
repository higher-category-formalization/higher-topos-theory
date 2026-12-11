module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Simplicial categories in each degree

A small simplicial category gives a simplicial diagram of ordinary categories
with one fixed object type. Enriched functors are the natural transformations
between these diagrams. Conversely, compatible identifications of the object
types assemble the hom sets of such a diagram into a simplicial enrichment.
This prepares the small colimits of simplicial categories used just before
HTT Example 1.1.5.9.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory
noncomputable section

/-- The ordinary category with the original objects and the hom simplices in degree `n`. -/
@[expose, instance_reducible]
def homCategoryAtDegree (C : SmallSimplicialCategory.{u}) (n : SimplexCategoryᵒᵖ) :
    Category.{u} C where
  Hom X Y := (X ⟶[SSet.{u}] Y).obj n
  id X := (eId SSet.{u} X).app n PUnit.unit
  comp {X Y Z} f g := (eComp SSet.{u} X Y Z).app n ⟨f, g⟩
  id_comp {X Y} f := congr($(e_id_comp SSet.{u} X Y).app n f)
  comp_id {X Y} f := congr($(e_comp_id SSet.{u} X Y).app n f)
  assoc {W X Y Z} f g h := congr($(e_assoc SSet.{u} W X Y Z).app n ⟨f, g, h⟩)

/-- Bundle the ordinary category in one simplicial degree. -/
abbrev degreeCat (C : SmallSimplicialCategory.{u}) (n : SimplexCategoryᵒᵖ) :
    Cat.{u, u} :=
  letI := homCategoryAtDegree C n
  Cat.of C

/-- An enriched functor acting on one degree of the hom simplicial sets. -/
abbrev degreeFunctor {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (n : SimplexCategoryᵒᵖ) : degreeCat C n ⥤ degreeCat D n where
  obj := F.obj
  map {X Y} f := (F.map X Y).app n f
  map_id X := congr($(F.map_id X).app n PUnit.unit)
  map_comp {X Y Z} f g := congr($(F.map_comp X Y Z).app n ⟨f, g⟩)

/-- A simplex operator acting on the homs and fixing every object. -/
abbrev degreeRestriction (C : SmallSimplicialCategory.{u})
    {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n) : degreeCat C m ⥤ degreeCat C n where
  obj X := X
  map {X Y} f := ((show C from X) ⟶[SSet.{u}] (show C from Y)).map α f
  map_id X := ((eId SSet.{u} (show C from X)).naturality_apply α PUnit.unit).symm
  map_comp {X Y Z} f g :=
    ((eComp SSet.{u} (show C from X) (show C from Y) (show C from Z)).naturality_apply α
      ⟨f, g⟩).symm

/-- The simplicial diagram of ordinary categories attached to one simplicial category. -/
abbrev degreewiseCategory (C : SmallSimplicialCategory.{u}) : SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj := degreeCat C
  map α := (degreeRestriction C α).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact CategoryTheory.Functor.map_id_apply ((show C from X) ⟶[SSet.{u}] (show C from Y)) n f
  map_comp α β := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro X Y f
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact CategoryTheory.Functor.map_comp_apply ((show C from X) ⟶[SSet.{u}] (show C from Y)) α β f

/-- Send a small simplicial category to the categories of its hom simplices in each degree.
The simplex operators act as the identity on objects. -/
@[expose]
def degreewiseCategories :
    SmallSimplicialCategory.{u} ⥤ SimplexCategoryᵒᵖ ⥤ Cat.{u, u} where
  obj := degreewiseCategory
  map F := {
    app n := (degreeFunctor F n).toCatHom
    naturality m n α := by
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro X Y f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact (F.map X Y).naturality_apply α f }
  map_id C := by
    rfl
  map_comp F G := by
    rfl


private theorem homCastDegree (D : SmallSimplicialCategory.{u}) (n : SimplexCategoryᵒᵖ)
    {a a' b b' : D} (ha : a = a') (hb : b = b')
    (f : (a ⟶[SSet.{u}] b).obj n) :
    let := homCategoryAtDegree D n
    (eqToHom (show (a ⟶[SSet.{u}] b) = (a' ⟶[SSet.{u}] b') by rw [ha, hb])).app n f =
      eqToHom ha.symm ≫ f ≫ eqToHom hb := by
  subst a' b'
  simp
  exact (@Category.comp_id D (homCategoryAtDegree D n) a b f).symm

private theorem degreewiseFaithful : degreewiseCategories.{u}.Faithful where
  map_injective {C D F G} eq := by
    have eqn (n : SimplexCategoryᵒᵖ) : degreeFunctor F n = degreeFunctor G n :=
      congrArg (fun (η : degreewiseCategory C ⟶ degreewiseCategory D) ↦
        (η.app n).toFunctor) eq
    have eqObj (x : C) : F.obj x = G.obj x :=
      CategoryTheory.Functor.congr_obj (eqn (op ⦋0⦌)) x
    refine EnrichedFunctor.ext _ eqObj ?_
    intro X Y
    ext n : 2
    ext f
    let := homCategoryAtDegree D n
    change (eqToHom (by rw [eqObj X, eqObj Y]) :
      (F.obj X ⟶[SSet.{u}] F.obj Y) ⟶ (G.obj X ⟶[SSet.{u}] G.obj Y)).app n
        ((F.map X Y).app n f) = (G.map X Y).app n f
    rw [homCastDegree D n (eqObj X) (eqObj Y)]
    have h := CategoryTheory.Functor.congr_hom (eqn n) f
    change (F.map X Y).app n f = eqToHom (eqObj X) ≫ (G.map X Y).app n f ≫
      eqToHom (eqObj Y).symm at h
    rw [h]
    simp [Category.assoc, eqToHom_trans_assoc]


variable {C D : SmallSimplicialCategory.{u}}

private def assembledFunctorObj (η : degreewiseCategory C ⟶ degreewiseCategory D) (X : C) : D :=
  (η.app (op ⦋0⦌)).toFunctor.obj X

private theorem assembledFunctor_obj_eq (η : degreewiseCategory C ⟶ degreewiseCategory D)
    (n : SimplexCategoryᵒᵖ) (X : C) :
    (η.app n).toFunctor.obj X = assembledFunctorObj η X := by
  let α : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  exact congrArg (fun f ↦ f.toFunctor.obj X) (η.naturality α)

private theorem restriction_cast {m n : SimplexCategoryᵒᵖ} (α : m ⟶ n)
    {X X' Y Y' : D} (hx : X = X') (hy : Y = Y')
    (f : (X ⟶[SSet.{u}] Y).obj m) :
    letI := homCategoryAtDegree D m
    (X' ⟶[SSet.{u}] Y').map α (eqToHom hx.symm ≫ f ≫ eqToHom hy) =
      letI := homCategoryAtDegree D n
      eqToHom hx.symm ≫ (X ⟶[SSet.{u}] Y).map α f ≫ eqToHom hy := by
  subst X' Y'
  have leftEq :
      letI := homCategoryAtDegree D m
      (𝟙 X ≫ f ≫ 𝟙 Y : (X ⟶[SSet.{u}] Y).obj m) = f := by
    let := homCategoryAtDegree D m
    simp only [Category.comp_id, Category.id_comp]
  have rightEq :
      letI := homCategoryAtDegree D n
      (𝟙 X ≫ (X ⟶[SSet.{u}] Y).map α f ≫ 𝟙 Y : (X ⟶[SSet.{u}] Y).obj n) =
        (X ⟶[SSet.{u}] Y).map α f := by
    let := homCategoryAtDegree D n
    simp only [Category.comp_id, Category.id_comp]
  exact (congrArg ((X ⟶[SSet.{u}] Y).map α) leftEq).trans rightEq.symm

set_option backward.isDefEq.respectTransparency false in
private def assembledFunctorMap (η : degreewiseCategory C ⟶ degreewiseCategory D) (X Y : C) :
    (X ⟶[SSet.{u}] Y) ⟶ (assembledFunctorObj η X ⟶[SSet.{u}] assembledFunctorObj η Y) where
  app n := ↾fun f ↦ eqToHom (assembledFunctor_obj_eq η n X).symm ≫
    (η.app n).toFunctor.map f ≫ eqToHom (assembledFunctor_obj_eq η n Y)
  naturality m n α := by
    ext f
    let eg := congrArg Cat.Hom.toFunctor (η.naturality α)
    have h := CategoryTheory.Functor.congr_hom eg f
    change eqToHom _ ≫ (η.app n).toFunctor.map ((X ⟶[SSet.{u}] Y).map α f) ≫ eqToHom _ =
      (assembledFunctorObj η X ⟶[SSet.{u}] assembledFunctorObj η Y).map α
        (eqToHom _ ≫ (η.app m).toFunctor.map f ≫ eqToHom _)
    change (η.app n).toFunctor.map ((X ⟶[SSet.{u}] Y).map α f) =
      eqToHom _ ≫ (degreeRestriction D α).map ((η.app m).toFunctor.map f) ≫ eqToHom _ at h
    rw [h]
    refine Eq.trans ?_ (restriction_cast α (assembledFunctor_obj_eq η m X)
      (assembledFunctor_obj_eq η m Y) ((η.app m).toFunctor.map f)).symm
    let := homCategoryAtDegree D n
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

private def assembledFunctor (η : degreewiseCategory C ⟶ degreewiseCategory D) : EnrichedFunctor SSet.{u} C D where
  obj := assembledFunctorObj η
  map := assembledFunctorMap η
  map_id X := by
    ext n : 2
    ext x
    cases x
    change eqToHom _ ≫ (η.app n).toFunctor.map (𝟙 _) ≫ eqToHom _ = 𝟙 _
    simp [eqToHom_trans]
  map_comp X Y Z := by
    ext n : 2
    ext ⟨f, g⟩
    change eqToHom _ ≫ (η.app n).toFunctor.map (f ≫ g) ≫ eqToHom _ =
      (eqToHom _ ≫ (η.app n).toFunctor.map f ≫ eqToHom _) ≫
        eqToHom _ ≫ (η.app n).toFunctor.map g ≫ eqToHom _
    have h := @CategoryTheory.Functor.map_comp (degreeCat C n) _ (degreeCat D n)
      _ (η.app n).toFunctor X Y Z f g
    rw [h]
    simp [Category.assoc, eqToHom_trans_assoc]

private theorem degreewiseFull : degreewiseCategories.{u}.Full where
  map_surjective {C D} η := by
    refine ⟨assembledFunctor η, ?_⟩
    apply NatTrans.ext
    funext n
    apply Cat.Hom.ext
    change degreeFunctor (assembledFunctor η) n = (η.app n).toFunctor
    refine CategoryTheory.Functor.ext (F := degreeFunctor (assembledFunctor η) n)
      (G := (η.app n).toFunctor) (fun X ↦ (assembledFunctor_obj_eq η n X).symm) ?_
    intro X Y f
    rfl

/-- A single object type identified with the objects in every degree of a simplicial
diagram of categories. The identifications are compatible with all simplex operators. -/
structure FixedObjects (F : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) where
  /-- The common type of objects. -/
  Obj : Type u
  /-- The identification with the objects in each degree. -/
  objEquiv : ∀ n, Obj ≃ F.obj n
  /-- Under these identifications each operator leaves the objects fixed. -/
  naturality : ∀ {m n} (α : m ⟶ n) (x : Obj),
    (F.map α).toFunctor.obj (objEquiv m x) = objEquiv n x

/-- Enriched functors are exactly the natural transformations of the degreewise
ordinary categories. -/
def degreewiseCategoriesFullyFaithful : degreewiseCategories.{u}.FullyFaithful := by
  letI := degreewiseFaithful.{u}
  letI := degreewiseFull.{u}
  exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _

/-- Forget the enrichment and keep the object type and function on objects. -/
@[expose]
def simplicialCategoryObjects : SmallSimplicialCategory.{u} ⥤ Type u where
  obj C := C
  map F := ↾F.obj
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The diagram of object sets is naturally the constant diagram at the original objects. -/
@[expose]
def degreewiseCategoriesObjectsIso :
    degreewiseCategories.{u} ⋙
        (CategoryTheory.Functor.whiskeringRight SimplexCategoryᵒᵖ Cat.{u, u} (Type u)).obj
          Cat.objects ≅ simplicialCategoryObjects ⋙ CategoryTheory.Functor.const SimplexCategoryᵒᵖ :=
  Iso.refl _

variable {F : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (I : FixedObjects F)

/-- The simplicial hom between two fixed objects, with transport along each object equivalence. -/
abbrev assembledHom (x y : I.Obj) : SSet.{u} where
  obj n := I.objEquiv n x ⟶ I.objEquiv n y
  map α := ↾fun f ↦ eqToHom (I.naturality α x).symm ≫ (F.map α).toFunctor.map f ≫
    eqToHom (I.naturality α y)
  map_id n := by
    ext f
    change eqToHom _ ≫ (F.map (𝟙 n)).toFunctor.map f ≫ eqToHom _ = f
    have aux (G : F.obj n ⟶ F.obj n)
        (hx : G.toFunctor.obj (I.objEquiv n x) = I.objEquiv n x)
        (hy : G.toFunctor.obj (I.objEquiv n y) = I.objEquiv n y)
        (e : G = 𝟙 _) :
        eqToHom hx.symm ≫ G.toFunctor.map f ≫ eqToHom hy = f := by
      subst G
      simp
    exact aux _ (I.naturality (𝟙 n) x) (I.naturality (𝟙 n) y) (F.map_id n)
  map_comp α β := by
    ext f
    change eqToHom _ ≫ (F.map (α ≫ β)).toFunctor.map f ≫ eqToHom _ =
      eqToHom _ ≫ (F.map β).toFunctor.map
        (eqToHom _ ≫ (F.map α).toFunctor.map f ≫ eqToHom _) ≫ eqToHom _
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans]
    rename_i m n p
    have aux {G G' : F.obj m ⟶ F.obj p}
        (e : G = G')
        (hx : G.toFunctor.obj (I.objEquiv m x) = I.objEquiv p x)
        (hy : G.toFunctor.obj (I.objEquiv m y) = I.objEquiv p y)
        (hx' : G'.toFunctor.obj (I.objEquiv m x) = I.objEquiv p x)
        (hy' : G'.toFunctor.obj (I.objEquiv m y) = I.objEquiv p y) :
        eqToHom hx.symm ≫ G.toFunctor.map f ≫ eqToHom hy =
          eqToHom hx'.symm ≫ G'.toFunctor.map f ≫ eqToHom hy' := by
      subst G'
      rfl
    exact aux (F.map_comp α β) (I.naturality (α ≫ β) x) (I.naturality (α ≫ β) y)
      ((congrArg (F.map β).toFunctor.obj (I.naturality α x)).trans (I.naturality β x))
      ((congrArg (F.map β).toFunctor.obj (I.naturality α y)).trans (I.naturality β y))

/-- Enrichment on the common object type given by the homs, identities and composition
in each degree. -/
@[expose, instance_reducible]
def assembledEnrichment : EnrichedCategory SSet.{u} I.Obj where
  Hom := assembledHom I
  id x := {
    app n := ↾fun _ ↦ 𝟙 (I.objEquiv n x)
    naturality m n α := by
      ext t
      change 𝟙 (I.objEquiv n x) =
        eqToHom _ ≫ (F.map α).toFunctor.map (𝟙 (I.objEquiv m x)) ≫ eqToHom _
      simp [eqToHom_trans] }
  comp x y z := {
    app n := ↾fun p ↦ p.1 ≫ p.2
    naturality m n α := by
      ext ⟨f, g⟩
      change (eqToHom _ ≫ (F.map α).toFunctor.map f ≫ eqToHom _) ≫
          eqToHom _ ≫ (F.map α).toFunctor.map g ≫ eqToHom _ =
        eqToHom _ ≫ (F.map α).toFunctor.map (f ≫ g) ≫ eqToHom _
      rw [CategoryTheory.Functor.map_comp]
      simp [Category.assoc, eqToHom_trans_assoc] }
  id_comp x y := by
    ext n : 2
    ext f
    change 𝟙 _ ≫ f = f
    simp
  comp_id x y := by
    ext n : 2
    ext f
    change f ≫ 𝟙 _ = f
    simp
  assoc w x y z := by
    ext n : 2
    ext ⟨f, g, h⟩
    change (f ≫ g) ≫ h = f ≫ g ≫ h
    exact Category.assoc _ _ _

/-- Assemble a simplicial category from a simplicial diagram of categories with fixed objects.
Its mapping simplicial sets use the hom types in the given degrees. -/
@[expose]
def simplicialCategoryOfFixedObjects : SmallSimplicialCategory.{u} :=
  letI := assembledEnrichment I
  EnrichedCat.of SSet.{u} I.Obj

/-- The comparison in a single degree uses the supplied object equivalence and
is the identity on the corresponding hom types. -/
abbrev assemblyComparison (n : SimplexCategoryᵒᵖ) :
    degreeCat (simplicialCategoryOfFixedObjects I) n ⥤ F.obj n where
  obj := I.objEquiv n
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def assemblyComparisonNat : degreewiseCategory (simplicialCategoryOfFixedObjects I) ⟶ F where
  app n := (assemblyComparison I n).toCatHom
  naturality m n α := by
    apply Cat.Hom.ext
    change degreeRestriction (simplicialCategoryOfFixedObjects I) α ⋙ assemblyComparison I n =
      assemblyComparison I m ⋙ (F.map α).toFunctor
    refine CategoryTheory.Functor.ext (fun X ↦ (I.naturality α X).symm) ?_
    intro X Y f
    rfl

/-- The inverse comparison in a degree transports morphisms along the inverse
object equivalence. -/
abbrev assemblyInverse (n : SimplexCategoryᵒᵖ) :
    F.obj n ⥤ degreeCat (simplicialCategoryOfFixedObjects I) n where
  obj := (I.objEquiv n).symm
  map {a b} f := show I.objEquiv n ((I.objEquiv n).symm a) ⟶
      I.objEquiv n ((I.objEquiv n).symm b) from
    eqToHom ((I.objEquiv n).apply_symm_apply a) ≫ f ≫
      eqToHom ((I.objEquiv n).apply_symm_apply b).symm
  map_id a := by
    change eqToHom _ ≫ 𝟙 a ≫ eqToHom _ =
      𝟙 (I.objEquiv n ((I.objEquiv n).symm a))
    simp [eqToHom_trans]
  map_comp {a b c} f g := by
    change eqToHom _ ≫ (f ≫ g) ≫ eqToHom _ =
      (eqToHom _ ≫ f ≫ eqToHom _) ≫ eqToHom _ ≫ g ≫ eqToHom _
    simp [Category.assoc, eqToHom_trans_assoc]


variable {F : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (I : FixedObjects F)

private theorem assemblyComparisonFaithful (n : SimplexCategoryᵒᵖ) :
    (assemblyComparison I n).Faithful where
  map_injective h := h

/-- The comparison functor and its inverse are a strict isomorphism of categories
in each degree. -/
@[expose]
def assemblyDegreeIso (n : SimplexCategoryᵒᵖ) :
    degreeCat (simplicialCategoryOfFixedObjects I) n ≅ F.obj n where
  hom := (assemblyComparison I n).toCatHom
  inv := (assemblyInverse I n).toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change assemblyComparison I n ⋙ assemblyInverse I n = 𝟭 _
    refine CategoryTheory.Functor.ext (fun X ↦ (I.objEquiv n).symm_apply_apply X) ?_
    intro X Y f
    let := assemblyComparisonFaithful I n
    apply (assemblyComparison I n).map_injective
    rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    change assemblyInverse I n ⋙ assemblyComparison I n = 𝟭 _
    refine CategoryTheory.Functor.ext (fun X ↦ (I.objEquiv n).apply_symm_apply X) ?_
    intro X Y f
    rfl

/-- Taking the categories in each degree recovers the original simplicial diagram. -/
@[expose]
def degreewiseCategoryOfFixedObjectsIso :
    degreewiseCategories.obj (simplicialCategoryOfFixedObjects I) ≅ F :=
  NatIso.ofComponents (assemblyDegreeIso I) (by
    intro m n α
    exact (assemblyComparisonNat I).naturality α)

/-- The comparison uses the prescribed identification of objects in each degree. -/
@[simp]
theorem degreewiseCategoryOfFixedObjectsIso_hom_obj (n : SimplexCategoryᵒᵖ) (x : I.Obj) :
    ((degreewiseCategoryOfFixedObjectsIso I).hom.app n).toFunctor.obj x = I.objEquiv n x :=
  (rfl)

/-- The comparison on morphisms is the identity on the indicated hom type. -/
@[simp]
theorem degreewiseCategoryOfFixedObjectsIso_hom_map (n : SimplexCategoryᵒᵖ) (x y : I.Obj)
    (f : I.objEquiv n x ⟶ I.objEquiv n y) :
    ((degreewiseCategoryOfFixedObjectsIso I).hom.app n).toFunctor.map
        (X := x) (Y := y) f ≫ eqToHom (degreewiseCategoryOfFixedObjectsIso_hom_obj I n y) =
      eqToHom (degreewiseCategoryOfFixedObjectsIso_hom_obj I n x) ≫ f := by
  exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- A simplicial diagram of categories comes from a simplicial category
exactly when its simplicial set of objects is isomorphic to a constant one
(HTT Remark 1.1.4.2). -/
theorem exists_degreewiseCategoriesIso_iff_constantObjects
    (D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}) :
    (∃ C : SmallSimplicialCategory.{u}, Nonempty (degreewiseCategories.obj C ≅ D)) ↔
    ∃ X : Type u, Nonempty
      (D ⋙ Cat.objects ≅ (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj X) := by
  constructor
  · rintro ⟨C, ⟨e⟩⟩
    exact ⟨simplicialCategoryObjects.obj C, ⟨
      CategoryTheory.Functor.isoWhiskerRight e.symm Cat.objects ≪≫ degreewiseCategoriesObjectsIso.app C⟩⟩
  · rintro ⟨X, ⟨e⟩⟩
    let I : FixedObjects D :=
      { Obj := X
        objEquiv := fun n ↦ (e.symm.app n).toEquiv
        naturality := fun α x ↦ (ConcreteCategory.congr_hom (e.inv.naturality α) x).symm }
    exact ⟨simplicialCategoryOfFixedObjects I, ⟨degreewiseCategoryOfFixedObjectsIso I⟩⟩

end
end HigherToposTheory
