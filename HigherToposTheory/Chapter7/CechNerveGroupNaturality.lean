module

public import HigherToposTheory.Chapter7.GroupObjectMultiplication
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.GroupObjectMultiplication
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all HigherToposTheory.Chapter7.NerveGroupObjects

/-!
# The multiplication of the Čech nerve, naturally

The functor `eilenbergMacLaneOneToGrp` takes a point `v : 1 ⟶ X` to the group whose multiplication
is the face map `d₁ : U₂ ⟶ U₁` of the Čech nerve `U` of `v`. In
`HigherToposTheory.Chapter7.GroupObjectMultiplication` this is an isomorphism for each `v`. Here the
isomorphism of `U₁` with the group is natural in `v`.

- `MulFaces S i`: under `i : S₁ ⟶ G` the multiplication of `G` is given by the faces of `S`.
- `exists_natIso_mulFaces_eilenbergMacLaneOneToGrp`: the natural isomorphism.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe v v' u u'

namespace HigherToposTheory

noncomputable section

section Multiplication

variable {B : Type u} [Category.{v} B] [CartesianMonoidalCategory B]

/-- Under the morphism `i : S₁ ⟶ G` one has `d₁ = d₀ * d₂`. -/
@[expose] def MulFaces (S : SimplicialObject B) {G : B} [MonObj G] (i : S.obj (op ⦋1⦌) ⟶ G) :
    Prop :=
  (S.δ 0 ≫ i) * (S.δ 2 ≫ i) = S.δ 1 ≫ i

theorem MulFaces.comp_hom {S S' : SimplicialObject B} {G : B} [MonObj G]
    {i : S.obj (op ⦋1⦌) ⟶ G} (h : MulFaces S i) (e : S' ⟶ S) :
    MulFaces S' (e.app (op ⦋1⦌) ≫ i) := by
  have key (k : Fin 3) : S'.δ k ≫ e.app (op ⦋1⦌) ≫ i = e.app (op ⦋2⦌) ≫ S.δ k ≫ i := by
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ i) (e.naturality _)
  rw [MulFaces, key, key, key, ← MonObj.comp_mul, h]

/-- A monoidal functor preserves the property. -/
theorem MulFaces.map {A : Type u'} [Category.{v'} A] [CartesianMonoidalCategory A]
    (F : B ⥤ A) [F.Monoidal] {S : SimplicialObject B} {G : B} [MonObj G]
    {i : S.obj (op ⦋1⦌) ⟶ G} (h : MulFaces S i) :
    letI := F.monObjObj G
    MulFaces (S ⋙ F) (G := F.obj G) (F.map i) := by
  let _ := F.monObjObj G
  have key (k : Fin 3) : SimplicialObject.δ (S ⋙ F) k ≫ F.map i = F.map (S.δ k ≫ i) :=
    (F.map_comp _ _).symm
  rw [MulFaces, key, key, key, ← Functor.map_mul, h]

private theorem MulFaces.of_map {A : Type u'} [Category.{v'} A] [CartesianMonoidalCategory A]
    (F : B ⥤ A) [F.Monoidal] [F.Faithful] {S : SimplicialObject B} {G : B} [MonObj G]
    {i : S.obj (op ⦋1⦌) ⟶ G}
    (h : letI := F.monObjObj G; MulFaces (S ⋙ F) (G := F.obj G) (F.map i)) : MulFaces S i := by
  let _ := F.monObjObj G
  have key (k : Fin 3) : F.map (S.δ k ≫ i) = SimplicialObject.δ (S ⋙ F) k ≫ F.map i :=
    F.map_comp _ _
  refine F.map_injective ?_
  rw [Functor.map_mul, key, key, key]
  exact h

/-- Composition with a homomorphism. -/
theorem MulFaces.comp_isMonHom {S : SimplicialObject B} {G G' : B} [MonObj G] [MonObj G']
    {i : S.obj (op ⦋1⦌) ⟶ G} (h : MulFaces S i) (f : G ⟶ G') [IsMonHom f] :
    MulFaces S (i ≫ f) := by
  rw [MulFaces, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← h, MonObj.mul_comp]

end Multiplication

/-! ### Isomorphisms of functors with identities as components -/

section Identities

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]

private def HasIdComponents {F G : A ⥤ B} (e : F ≅ G) : Prop :=
  ∀ a, ∃ h : F.obj a = G.obj a, e.hom.app a = eqToHom h

private theorem HasIdComponents.trans {F G H : A ⥤ B} {e : F ≅ G} {e' : G ≅ H}
    (h : HasIdComponents e) (h' : HasIdComponents e') : HasIdComponents (e ≪≫ e') := by
  intro a
  obtain ⟨h₁, h₂⟩ := h a
  obtain ⟨h₁', h₂'⟩ := h' a
  exact ⟨h₁.trans h₁', by rw [Iso.trans_hom, NatTrans.comp_app, h₂, h₂', eqToHom_trans]⟩

private theorem HasIdComponents.symm {F G : A ⥤ B} {e : F ≅ G}
    (h : HasIdComponents e) : HasIdComponents e.symm := by
  intro a
  obtain ⟨h₁, h₂⟩ := h a
  refine ⟨h₁.symm, ?_⟩
  have h₃ : e.inv.app a ≫ e.hom.app a = 𝟙 _ := e.inv_hom_id_app a
  rw [h₂] at h₃
  change e.inv.app a = _
  rw [← Category.comp_id (e.inv.app a), ← eqToHom_refl _ rfl, ← eqToHom_trans h₁ h₁.symm,
    ← Category.assoc, h₃, Category.id_comp]

private theorem HasIdComponents.whiskerLeft {D : Type*} [Category* D] (K : D ⥤ A) {F G : A ⥤ B}
    {e : F ≅ G} (h : HasIdComponents e) : HasIdComponents (Functor.isoWhiskerLeft K e) :=
  fun d ↦ h (K.obj d)

private theorem HasIdComponents.whiskerRight {D : Type*} [Category* D] {F G : A ⥤ B}
    {e : F ≅ G} (h : HasIdComponents e) (K : B ⥤ D) :
    HasIdComponents (Functor.isoWhiskerRight e K) := by
  intro a
  obtain ⟨h₁, h₂⟩ := h a
  exact ⟨congrArg K.obj h₁, (congrArg K.map h₂).trans (eqToHom_map K h₁)⟩

private theorem hasIdComponents_eqToIso {F G : A ⥤ B} (h : F = G) :
    HasIdComponents (eqToIso h) := by
  subst h
  exact fun a ↦ ⟨rfl, rfl⟩

private theorem hasIdComponents_mapHomotopyCategoryCompIso {X Y Z : SSet.{u}} (a : X ⟶ Y)
    (b : Y ⟶ Z) : HasIdComponents (IntervalCorrespondence.mapHomotopyCategoryCompIso a b) := by
  intro x
  induction x with | _ x
  exact ⟨rfl, rfl⟩

private theorem hasIdComponents_unitIso {D : SSet.{u}} (U : SimplicialObjectIn D) :
    HasIdComponents (homotopySimplicialObjectUnitIso U) :=
  ((hasIdComponents_eqToIso _).whiskerLeft _).trans
    (((hasIdComponents_mapHomotopyCategoryCompIso _ _).whiskerLeft _).symm.whiskerRight _)

private theorem hasIdComponents_nerveIso {E E' : Type u} [Category.{v} E] [Category.{v} E']
    (F : E ⥤ E') : HasIdComponents (toHomotopyNerveIso F) :=
  fun a ↦ ⟨congrArg HomotopyCategory.mk (nerveMap_app_nerveEquiv_symm F a), rfl⟩

private theorem hasIdComponents_nerveMapIso {A E : Type u} [SmallCategory A] [SmallCategory E]
    (V : SimplicialObject A) (F : A ⥤ E) :
    HasIdComponents (homotopySimplicialObjectNerveMapIso V F) :=
  (((hasIdComponents_eqToIso _).trans
    ((((hasIdComponents_mapHomotopyCategoryCompIso _ _).symm.trans
      (hasIdComponents_eqToIso _)).whiskerLeft _ |>.trans
        (hasIdComponents_nerveIso _)).whiskerLeft _)).whiskerRight _).trans
    ((hasIdComponents_eqToIso _).whiskerLeft _)

end Identities

/-! ### Group objects of the nerve of an ordinary category -/

section Ordinary

private theorem mulFaces_barConstruction {C : Type u} [SmallCategory C]
    [CartesianMonoidalCategory C] (G : Grp C) :
    MulFaces ((barConstruction C).obj G).obj (G := G.X) (barConstructionOneIso.hom.app G) := by
  let S := ((barConstruction C).obj G).obj
  let i : S.obj (op ⦋1⦌) ≅ G.X := barConstructionOneIso.app G
  have key {Y : C} (a : Y ⟶ S.obj (op ⦋1⦌)) : a ≫ i.hom =
      nerveArrow ((barConstructionHomIso G Y).hom.app (op ⦋1⦌) a) := by
    have h := (Yoneda.fullyFaithful.whiskeringRight (Grp C)).map_preimage
      (X := barConstruction C ⋙ IsOrdinaryGroupObject.ι ⋙
        (evaluation SimplexCategoryᵒᵖ C).obj (op ⦋1⦌)) (Y := Grp.forget C)
      (Functor.isoWhiskerRight barConstructionCompIso
        ((evaluation SimplexCategoryᵒᵖ (Cᵒᵖ ⥤ Type u)).obj (op ⦋1⦌)) ≪≫
      Functor.isoWhiskerLeft yonedaGrp
        ((Functor.whiskeringRight Cᵒᵖ GrpCat.{u} (Type u)).mapIso groupNerveOneIso)).hom
    exact ConcreteCategory.congr_hom (congr_app (congr_app h G) (op Y)) a
  change (S.δ 0 ≫ i.hom) * (S.δ 2 ≫ i.hom) = S.δ 1 ≫ i.hom
  rw [key, key, key]
  let Y := S.obj (op ⦋2⦌)
  let u : Y ⟶ S.obj (op ⦋2⦌) := 𝟙 _
  let φ := (barConstructionHomIso G Y).hom
  let s : (groupNerve.obj ((yonedaGrp.obj G).obj (op Y))) _⦋2⦌ := φ.app (op ⦋2⦌) u
  have hs (k : Fin 3) : φ.app (op ⦋1⦌) (S.δ k) =
      (groupNerve.obj ((yonedaGrp.obj G).obj (op Y))).δ k s := by
    have h := ConcreteCategory.congr_hom (φ.naturality (SimplexCategory.δ k).op) u
    refine Eq.trans ?_ h
    exact congrArg (φ.app (op ⦋1⦌)) (Category.id_comp (S.δ k)).symm
  rw [hs, hs, hs]
  exact (nerveArrow_δ_one s).symm

attribute [local instance] smallCartesian smallUpMonoidal

variable (E : Type u) [SmallCategory E] [CartesianMonoidalCategory E]

/-- The term of degree `1` of a group object in the category of simplicial objects. -/
private abbrev groupOne : (IsOrdinaryGroupObject (C := AsSmall.{0} E)).FullSubcategory ⥤ E :=
  IsOrdinaryGroupObject.ι ⋙ (evaluation SimplexCategoryᵒᵖ (AsSmall.{0} E)).obj (op ⦋1⦌) ⋙
    smallDown E

private abbrev groupOf : (IsOrdinaryGroupObject (C := AsSmall.{0} E)).FullSubcategory ⥤ Grp E :=
  (smallBar E).inv ⋙ smallDown (Grp E)

private def groupOneIso : groupOne E ≅ groupOf E ⋙ Grp.forget E :=
  Functor.isoWhiskerRight (smallBar E).asEquivalence.counitIso.symm (groupOne E) ≪≫
    Functor.isoWhiskerLeft (groupOf E ⋙ (smallUp E).mapGrp)
      (Functor.isoWhiskerRight barConstructionOneIso (smallDown E))

private theorem mulFaces_groupOneIso
    (V : (IsOrdinaryGroupObject (C := AsSmall.{0} E)).FullSubcategory) :
    MulFaces (V.obj ⋙ smallDown E) (G := ((groupOf E).obj V).X) ((groupOneIso E).hom.app V) := by
  let G : Grp E := (groupOf E).obj V
  let e : V ⟶ (barConstruction (AsSmall.{0} E)).obj ((smallUp E).mapGrp.obj G) :=
    (smallBar E).asEquivalence.counitIso.inv.app V
  refine MulFaces.of_map (smallUp E) ?_
  exact (mulFaces_barConstruction ((smallUp E).mapGrp.obj G)).comp_hom
    (IsOrdinaryGroupObject.ι.map e)

/-- The functor to ordinary group objects. -/
private def toOrdinaryGroup : (groupObjects (nerve E) : SSet.{u}) ⟶
    nerve (IsOrdinaryGroupObject (C := AsSmall.{0} E)).FullSubcategory :=
  groupObjectsMap (smallNerveIso E).hom (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2) ≫
    (groupObjectsNerveIso (C := AsSmall.{0} E)).inv

private theorem toOrdinaryGroup_groupOf :
    toOrdinaryGroup E ≫ nerveMap (groupOf E) = groupObjectsToNerveGrp E :=
  Category.assoc _ _ _

omit [CartesianMonoidalCategory E] in
private theorem toOrdinaryGroup_groupOne :
    toOrdinaryGroup E ≫ nerveMap (groupOne E) = groupObjectsUnderlying (nerve E) := by
  have h : (groupObjectsNerveIso (C := AsSmall.{0} E)).inv ≫ nerveMap (groupOne E) =
      groupObjectsUnderlying _ ≫ (smallNerveIso E).inv := by
    rw [Iso.inv_comp_eq, groupObjectsUnderlying, groupObjectsNerveIso_hom, Category.assoc,
      groupObjectsNerveHom_ι_assoc, reassoc_of% ordinarySimplicialObjectNerveIso_hom_evalAtDegree]
    rfl
  rw [toOrdinaryGroup, Category.assoc, h, groupObjectsMap_underlying_assoc, Iso.hom_inv_id,
    Category.comp_id]

omit [CartesianMonoidalCategory E] in
private theorem nerveSimplicialObject_toOrdinaryGroup
    (U : (groupObjects (nerve E) : SSet.{u}) _⦋0⦌) :
    simplicialObjectVertexEquiv (nerve E) U.1 =
      nerveSimplicialObject (nerveEquiv ((toOrdinaryGroup E).app (op ⦋0⦌) U)).obj ≫
        nerveMap (smallDown E) := by
  let U₁ := (groupObjectsMap (smallNerveIso E).hom (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2)).app (op ⦋0⦌) U
  have h₂ := (simplicialObjectVertexEquiv_groupObjectsMap (smallNerveIso E).hom _ U).symm.trans
    (simplicialObjectVertexEquiv_eq_nerveSimplicialObject U₁)
  exact ((congrArg (· ≫ (smallNerveIso E).inv) h₂).symm.trans ((Category.assoc _ _ _).trans
    ((congrArg (simplicialObjectVertexEquiv (nerve E) U.1 ≫ ·)
      (smallNerveIso E).hom_inv_id).trans (Category.comp_id _)))).symm

end Ordinary

/-! ### Eilenberg-MacLane objects of degree `1` -/

section EilenbergMacLane

variable {C : SSet.{u}} (hC : ConnectivityAmbient C)

/-- The loop functor `EM_1(C) ⟶ τ≤0 C`, as the term of degree `1` of the Čech nerve. -/
def discreteCechLoop :
    (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ (truncatedObjects 0 C : SSet.{u}) :=
  discreteCechGroupObject hC ≫ groupObjectsUnderlying _

/-- The simplicial object of `τ≤0 C` given by the Čech nerve of `v`. -/
def discreteCechNerve (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
    SimplicialObjectIn (truncatedObjects 0 C : SSet.{u}) :=
  simplicialObjectVertexEquiv _ ((discreteCechGroupObject hC).app (op ⦋0⦌) v).1

theorem discreteCechNerve_ι (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
    letI := hC.quasicategory
    discreteCechNerve hC v ≫ (truncatedObjects 0 C).ι = simplicialObjectVertexEquiv C
      ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v.1) := by
  have := hC.quasicategory
  have h := ConcreteCategory.congr_hom
    (congr_app (discreteCechGroupObject_ι hC) (op ⦋0⦌)) v
  exact (simplicialObjectVertexEquiv_ihom_map (truncatedObjects 0 C).ι _).symm.trans
    (congrArg (simplicialObjectVertexEquiv C) h)

theorem discreteCechLoop_ι :
    letI := hC.quasicategory
    discreteCechLoop hC ≫ (truncatedObjects 0 C).ι =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1) ≫ (pointedObjects C).ι ≫
        cechUnderlyingGroupoid C hC.hasZeroTruncationLimits ≫ evalAtDegree C 1 := by
  have := hC.quasicategory
  have h := congrArg (· ≫ evalAtDegree C 1) (discreteCechGroupObject_ι hC)
  simp only [Category.assoc] at h
  rw [evalAtDegree, ihom_map_comp_evalAtVertex] at h
  rw [discreteCechLoop, groupObjectsUnderlying, Category.assoc, Category.assoc]
  exact h

variable [CartesianMonoidalCategory (discreteObjectsCategory C)]

/-- The functor `h(EM_1(C)) ⥤ Grp(Disc C)` given by `eilenbergMacLaneOneToGrp`. -/
def eilenbergMacLaneGrpFunctor :
    (eilenbergMacLaneObjects C 1 : SSet.{u}).HomotopyCategory ⥤ Grp (discreteObjectsCategory C) :=
  (transposed (E := Cat.of (Grp (discreteObjectsCategory C)))
    (eilenbergMacLaneOneToGrp hC)).toFunctor

/-- The value at `v` of the functor on homotopy categories. -/
theorem eilenbergMacLaneGrpFunctor_obj (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
    (eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk v) =
      nerveEquiv ((eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) v) :=
  transposed_obj (E := Cat.of (Grp (discreteObjectsCategory C))) _ v

/-- **The group of the Čech nerve, naturally.** The functor `v ↦ U₁` on `EM_1(C)`, where `U` is the
Čech nerve of `v`, is naturally isomorphic to the functor underlying `eilenbergMacLaneOneToGrp`, and
at every `v` the multiplication is given by the face map `d₁ : U₂ ⟶ U₁`. -/
theorem exists_natIso_mulFaces_eilenbergMacLaneOneToGrp :
    ∃ j : mapHomotopyCategory (discreteCechLoop hC) ≅
        eilenbergMacLaneGrpFunctor hC ⋙ Grp.forget (discreteObjectsCategory C),
      ∀ v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌,
        ∃ h : (homotopySimplicialObject (discreteCechNerve hC v)).obj (op ⦋1⦌) =
            (mapHomotopyCategory (discreteCechLoop hC)).obj (HomotopyCategory.mk v),
          MulFaces (B := discreteObjectsCategory C)
            (homotopySimplicialObject (discreteCechNerve hC v))
            (G := ((eilenbergMacLaneGrpFunctor hC).obj (HomotopyCategory.mk v)).X)
            (eqToHom h ≫ j.hom.app (HomotopyCategory.mk v)) := by
  let E := discreteObjectsCategory C
  let F := (IsOrdinaryGroupObject (C := AsSmall.{0} E)).FullSubcategory
  let g := groupObjectsMap (truncatedObjectsZeroToNerve C) (fun U ↦
    have := hC.quasicategory
    have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
    (isGroupObject_comp_iff_of_isCategoricalEquivalence
        isCategoricalEquivalence_truncatedObjectsZeroToNerve U).2)
  let ψ : (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶ nerve F :=
    discreteCechGroupObject hC ≫ g ≫ toOrdinaryGroup E
  let t : (eilenbergMacLaneObjects C 1 : SSet.{u}).HomotopyCategory ⥤ F :=
    (transposed (E := Cat.of F) ψ).toFunctor
  have ht (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
      t.obj (HomotopyCategory.mk v) = nerveEquiv (ψ.app (op ⦋0⦌) v) :=
    transposed_obj (E := Cat.of F) _ v
  have h₁ : t ⋙ groupOf E = eilenbergMacLaneGrpFunctor hC := by
    let U : Cat.of F ⟶ Cat.of (Grp E) := (groupOf E).toCatHom
    have h := congrArg Cat.Hom.toFunctor (transposed_comp_map ψ U)
    have h' : ψ ≫ nerveMap (groupOf E) = eilenbergMacLaneOneToGrp hC := by
      simp only [ψ, Category.assoc]
      rw [toOrdinaryGroup_groupOf]
      rfl
    exact h.symm.trans (congrArg (fun k ↦ (transposed (E := Cat.of (Grp E)) k).toFunctor) h')
  have h₂ : mapHomotopyCategory (discreteCechLoop hC) = t ⋙ groupOne E := by
    let U : Cat.of F ⟶ Cat.of E := (groupOne E).toCatHom
    have h := congrArg Cat.Hom.toFunctor (transposed_comp_map ψ U)
    have h' : ψ ≫ nerveMap (groupOne E) = discreteCechLoop hC ≫ truncatedObjectsZeroToNerve C := by
      simp only [ψ, Category.assoc]
      rw [toOrdinaryGroup_groupOne, groupObjectsMap_underlying]
      rfl
    exact (congrArg Cat.Hom.toFunctor (transposed_comp_unit (truncatedObjects 0 C : SSet.{u})
      (discreteCechLoop hC))).symm.trans ((congrArg (fun k ↦ (transposed (E := Cat.of E)
        k).toFunctor) h').symm.trans h)
  have h₃ (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
      ∃ e : homotopySimplicialObject (discreteCechNerve hC v) ≅
        (t.obj (HomotopyCategory.mk v)).obj ⋙ smallDown E, HasIdComponents e := by
    rw [ht]
    let U := (discreteCechGroupObject hC).app (op ⦋0⦌) v
    have h : discreteCechNerve hC v ≫ truncatedObjectsZeroToNerve C =
        nerveSimplicialObject (nerveEquiv (ψ.app (op ⦋0⦌) v)).obj ≫ nerveMap (smallDown E) :=
      (simplicialObjectVertexEquiv_groupObjectsMap _ _ U).symm.trans
        (nerveSimplicialObject_toOrdinaryGroup E (g.app (op ⦋0⦌) U))
    exact ⟨_, (hasIdComponents_unitIso (discreteCechNerve hC v)).trans
      ((hasIdComponents_eqToIso (congrArg (fun S ↦ homotopySimplicialObject S ⋙ ofHomotopyNerve E)
        h)).trans (hasIdComponents_nerveMapIso _ _))⟩
  have key (T : (eilenbergMacLaneObjects C 1 : SSet.{u}).HomotopyCategory ⥤ Grp E)
      (h₁ : t ⋙ groupOf E = T) : ∃ j : mapHomotopyCategory (discreteCechLoop hC) ≅
        T ⋙ Grp.forget E, ∀ v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌,
        ∃ h : (homotopySimplicialObject (discreteCechNerve hC v)).obj (op ⦋1⦌) =
            (mapHomotopyCategory (discreteCechLoop hC)).obj (HomotopyCategory.mk v),
          MulFaces (B := E) (homotopySimplicialObject (discreteCechNerve hC v))
            (G := (T.obj (HomotopyCategory.mk v)).X)
            (eqToHom h ≫ j.hom.app (HomotopyCategory.mk v)) := by
    subst h₁
    refine ⟨eqToIso h₂ ≪≫ Functor.isoWhiskerLeft t (groupOneIso E), fun v ↦ ?_⟩
    obtain ⟨e, he⟩ := h₃ v
    obtain ⟨h, h'⟩ := he (op ⦋1⦌)
    obtain ⟨k, k'⟩ := hasIdComponents_eqToIso h₂ (HomotopyCategory.mk v)
    refine ⟨h.trans k.symm, ?_⟩
    have h₄ : eqToHom (h.trans k.symm) ≫ (eqToIso h₂ ≪≫ Functor.isoWhiskerLeft t
        (groupOneIso E)).hom.app (HomotopyCategory.mk v) =
        e.hom.app (op ⦋1⦌) ≫ (groupOneIso E).hom.app (t.obj (HomotopyCategory.mk v)) := by
      rw [h', Iso.trans_hom, NatTrans.comp_app, k', ← Category.assoc, eqToHom_trans]
      rfl
    exact (congrArg (fun i ↦ MulFaces (B := E) (homotopySimplicialObject (discreteCechNerve hC v))
      (G := ((groupOf E).obj (t.obj (HomotopyCategory.mk v))).X) i) h₄).mpr
        ((mulFaces_groupOneIso E (t.obj (HomotopyCategory.mk v))).comp_hom e.hom)
  exact key _ h₁

end EilenbergMacLane

end

end HigherToposTheory
