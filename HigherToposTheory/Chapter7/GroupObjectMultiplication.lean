module

public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.NerveGroupObjects
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter2.NCategories
import all HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import all HigherToposTheory.Chapter7.GroupNerves
import all HigherToposTheory.Chapter7.NerveGroupObjects
import all HigherToposTheory.Chapter7.OrdinaryGroupObjects
import all HigherToposTheory.Chapter7.OrdinaryGroupObjectsEquivalence

/-!
# The multiplication of a group object

The multiplication of the group `G` with bar construction `U` is the face map `d₁ : U₂ ⟶ U₁`, where
`U₂` is the product of two copies of `U₁` with projections `d₀` and `d₂`.

- `HasFaceMultiplication S G`: the multiplication of `G` is given in this way by `S`.
- `homotopySimplicialObject U`: the simplicial object of the homotopy category given by `U`.
- `exists_hasFaceMultiplication_eilenbergMacLaneOneToGrp`: the group of an object `v : 1 ⟶ X` of
  `EM_1(C)` has the multiplication of the Čech nerve of `v`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial MonObj

universe v v' u u'

namespace HigherToposTheory

noncomputable section

/-! ### Multiplications given by a face map -/

section Multiplication

variable {B : Type u} [Category.{v} B] [CartesianMonoidalCategory B]

/-- The simplicial object `S` of `B` *has the multiplication of* the monoid object `G` if there is
an isomorphism `S₁ ≅ G` under which `d₁ = d₀ * d₂` as morphisms `S₂ ⟶ G`. -/
@[expose] def HasFaceMultiplication (S : SimplicialObject B) (G : B) [MonObj G] : Prop :=
  ∃ i : S.obj (op ⦋1⦌) ≅ G, (S.δ 0 ≫ i.hom) * (S.δ 2 ≫ i.hom) = S.δ 1 ≫ i.hom

/-- The property is invariant under isomorphisms of simplicial objects. -/
theorem HasFaceMultiplication.of_iso {S S' : SimplicialObject B} {G : B} [MonObj G]
    (h : HasFaceMultiplication S G) (e : S' ≅ S) : HasFaceMultiplication S' G := by
  obtain ⟨i, hi⟩ := h
  refine ⟨e.app (op ⦋1⦌) ≪≫ i, ?_⟩
  have key (k : Fin 3) : S'.δ k ≫ (e.app (op ⦋1⦌) ≪≫ i).hom =
      e.hom.app (op ⦋2⦌) ≫ S.δ k ≫ i.hom := by
    rw [Iso.trans_hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ i.hom) (e.hom.naturality _)
  rw [key, key, key, ← MonObj.comp_mul, hi]

/-- A fully faithful monoidal functor reflects the property. -/
theorem HasFaceMultiplication.of_map {A : Type u'} [Category.{v'} A] [CartesianMonoidalCategory A]
    (F : B ⥤ A) [F.Monoidal] [F.Full] [F.Faithful] {S : SimplicialObject B} {G : B} [MonObj G]
    (h : letI := F.monObjObj G; HasFaceMultiplication (S ⋙ F) (F.obj G)) :
    HasFaceMultiplication S G := by
  let _ := F.monObjObj G
  obtain ⟨i, hi⟩ := h
  refine ⟨F.preimageIso i, F.map_injective ?_⟩
  have key (k : Fin 3) : F.map (S.δ k ≫ (F.preimageIso i).hom) =
      SimplicialObject.δ (S ⋙ F) k ≫ i.hom := by
    rw [F.map_comp, F.preimageIso_hom, F.map_preimage]
    rfl
  rw [Functor.map_mul, key, key, key, hi]

/-- A monoidal functor preserves the property. -/
theorem HasFaceMultiplication.map {A : Type u'} [Category.{v'} A] [CartesianMonoidalCategory A]
    (F : B ⥤ A) [F.Monoidal] {S : SimplicialObject B} {G : B} [MonObj G]
    (h : HasFaceMultiplication S G) :
    letI := F.monObjObj G
    HasFaceMultiplication (S ⋙ F) (F.obj G) := by
  let _ := F.monObjObj G
  obtain ⟨i, hi⟩ := h
  refine ⟨F.mapIso i, ?_⟩
  have key (k : Fin 3) : SimplicialObject.δ (S ⋙ F) k ≫ (F.mapIso i).hom = F.map (S.δ k ≫ i.hom) :=
    (F.map_comp _ _).symm
  rw [key, key, key, ← Functor.map_mul, hi]

/-- Every pair of morphisms to `S₁` lifts to a morphism to `S₂` with these faces `d₂` and `d₀`. -/
@[expose] def LiftsFacePairs (S : SimplicialObject B) : Prop :=
  ∀ ⦃T : B⦄ (a b : T ⟶ S.obj (op ⦋1⦌)), ∃ c : T ⟶ S.obj (op ⦋2⦌), c ≫ S.δ 2 = a ∧ c ≫ S.δ 0 = b

omit [CartesianMonoidalCategory B] in
/-- The property is invariant under isomorphisms of simplicial objects. -/
theorem LiftsFacePairs.of_iso {S S' : SimplicialObject B} (h : LiftsFacePairs S) (e : S' ≅ S) :
    LiftsFacePairs S' := by
  intro T a b
  obtain ⟨c, hc₂, hc₀⟩ := h (a ≫ e.hom.app _) (b ≫ e.hom.app _)
  have key (k : Fin 3) : (c ≫ e.inv.app (op ⦋2⦌)) ≫ S'.δ k = (c ≫ S.δ k) ≫ e.inv.app _ := by
    rw [Category.assoc, Category.assoc]
    exact congrArg (c ≫ ·) (e.inv.naturality _).symm
  refine ⟨c ≫ e.inv.app _, ?_, ?_⟩
  · rw [key, hc₂, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  · rw [key, hc₀, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

/-- Two groups whose multiplications are given by the faces of the same simplicial object are
isomorphic. -/
theorem isMonHom_of_mul_faces {S : SimplicialObject B} (hS : LiftsFacePairs S) {G G' : B}
    [GrpObj G] [GrpObj G'] (i : S.obj (op ⦋1⦌) ≅ G) (j : S.obj (op ⦋1⦌) ≅ G')
    (hi : (S.δ 0 ≫ i.hom) * (S.δ 2 ≫ i.hom) = S.δ 1 ≫ i.hom)
    (hj : (S.δ 0 ≫ j.hom) * (S.δ 2 ≫ j.hom) = S.δ 1 ≫ j.hom) : IsMonHom (i.inv ≫ j.hom) := by
  have key {T : B} (a b : T ⟶ G) :
      (a * b) ≫ i.inv ≫ j.hom = (a ≫ i.inv ≫ j.hom) * (b ≫ i.inv ≫ j.hom) := by
    obtain ⟨c, hc₂, hc₀⟩ := hS (b ≫ i.inv) (a ≫ i.inv)
    have ha : a = c ≫ S.δ 0 ≫ i.hom := by
      rw [← Category.assoc, hc₀, Category.assoc, i.inv_hom_id, Category.comp_id]
    have hb : b = c ≫ S.δ 2 ≫ i.hom := by
      rw [← Category.assoc, hc₂, Category.assoc, i.inv_hom_id, Category.comp_id]
    have hab : a * b = c ≫ S.δ 1 ≫ i.hom := by rw [ha, hb, ← MonObj.comp_mul, hi]
    rw [hab, Category.assoc, Category.assoc, i.hom_inv_id_assoc, ← hj, MonObj.comp_mul,
      ← Category.assoc c, ← Category.assoc c, hc₀, hc₂, Category.assoc, Category.assoc]
  have h₁ := key (1 : 𝟙_ B ⟶ G) 1
  rw [mul_one] at h₁
  refine ⟨?_, ?_⟩
  · exact (congrArg (· ≫ i.inv ≫ j.hom) (MonObj.one_eq_one G)).trans
      ((left_eq_mul.1 h₁).trans (MonObj.one_eq_one G').symm)
  · have h := key (fst G G) (snd G G)
    rw [MonObj.mul_eq_mul, MonObj.mul_eq_mul, h, MonObj.comp_mul, tensorHom_fst, tensorHom_snd]

end Multiplication

/-! ### The bar construction -/

section Bar

variable {C : Type u} [SmallCategory C] [CartesianMonoidalCategory C]

/-- The bar construction of a group object `G` has the multiplication of `G`. -/
theorem hasFaceMultiplication_barConstruction (G : Grp C) :
    HasFaceMultiplication ((barConstruction C).obj G).obj G.X := by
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
  refine ⟨i, ?_⟩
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

end Bar

/-! ### Simplicial objects of the homotopy category -/

section Homotopy

/-- An ordinary category maps to the homotopy category of its nerve. -/
private def toHomotopyNerve (E : Type u) [Category.{v} E] : E ⥤ (nerve E).HomotopyCategory where
  obj a := HomotopyCategory.mk (nerveEquiv.symm a)
  map f := homMk (nerve.edgeMk f)
  map_id a := by
    rw [nerve.edgeMk_id]
    exact HomotopyCategory.homMk_id _
  map_comp f g :=
    (HomotopyCategory.homMk_comp_homMk
      ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some).symm

private theorem homMk_comp_eqToHom_of_edge {K : SSet.{u}} {a b a' b' : K _⦋0⦌} {e : Edge a b}
    {e' : Edge a' b'} (ha : a = a') (hb : b = b') (h : e.edge = e'.edge) :
    homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e' := by
  subst ha hb
  obtain rfl := Edge.ext h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem nerveMap_app_nerveEquiv_symm {E E' : Type u} [Category.{v} E] [Category.{v} E']
    (F : E ⥤ E') (a : E) :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (F.obj a) :=
  ComposableArrows.ext₀ rfl

private def toHomotopyNerveIso {E E' : Type u} [Category.{v} E] [Category.{v} E'] (F : E ⥤ E') :
    toHomotopyNerve E ⋙ mapHomotopyCategory (nerveMap F) ≅ F ⋙ toHomotopyNerve E' :=
  NatIso.ofComponents (fun a ↦ @eqToIso (nerve E').HomotopyCategory _ _ _
      (congrArg HomotopyCategory.mk (nerveMap_app_nerveEquiv_symm F a))) (by
      intro a b f
      refine homMk_comp_eqToHom_of_edge (e := (nerve.edgeMk f).map (nerveMap F))
        (e' := nerve.edgeMk (F.map f)) (nerveMap_app_nerveEquiv_symm F a)
          (nerveMap_app_nerveEquiv_symm F b) ?_
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id (F.map f))).symm)

/-- The indexing functor of simplicial objects. -/
private def simplexIndex :
    SimplexCategoryᵒᵖ ⥤ (simplexCategoryNerve.{u}).op.HomotopyCategory :=
  (AsSmall.up : SimplexCategory ⥤ AsSmall.{u} SimplexCategory).op ⋙ toHomotopyNerve _ ⋙
    mapHomotopyCategory (nerveOpIso (AsSmall.{u} SimplexCategory)).hom

/-- The simplicial object of the homotopy category of `C` given by a simplicial object of `C`. -/
def homotopySimplicialObject {C : SSet.{u}} (U : SimplicialObjectIn C) :
    SimplicialObject C.HomotopyCategory :=
  simplexIndex ⋙ mapHomotopyCategory U

/-- Homotopic simplicial objects give isomorphic simplicial objects of the homotopy category. -/
theorem homotopySimplicialObject_nonempty_iso {C : SSet.{u}} [C.Quasicategory]
    {U U' : SimplicialObjectIn C} (h : AreHomotopic U U') :
    Nonempty (homotopySimplicialObject U ≅ homotopySimplicialObject U') := by
  obtain ⟨e⟩ := h.nonempty_mapHomotopyCategory_iso
  exact ⟨Functor.isoWhiskerLeft simplexIndex e⟩

/-- `homotopySimplicialObject` is compatible with functors. -/
def homotopySimplicialObjectCompIso {C D : SSet.{u}} (U : SimplicialObjectIn C) (F : C ⟶ D) :
    homotopySimplicialObject (U ≫ F) ≅ homotopySimplicialObject U ⋙ mapHomotopyCategory F :=
  Functor.isoWhiskerLeft simplexIndex (IntervalCorrespondence.mapHomotopyCategoryCompIso U F)

private theorem nerveOpIso_hom_comp_nerveSimplicialObject {E : Type u} [SmallCategory E]
    (V : SimplicialObject E) :
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫ nerveSimplicialObject V =
      nerveMap (AsSmall.down.op ⋙ V) :=
  Iso.hom_inv_id_assoc (nerveOpIso (AsSmall.{u} SimplexCategory)) _

private def homotopySimplicialObjectNerveIso {E : Type u} [SmallCategory E]
    (V : SimplicialObject E) :
    homotopySimplicialObject (nerveSimplicialObject V) ≅ V ⋙ toHomotopyNerve E :=
  Functor.isoWhiskerLeft AsSmall.up.op
    (Functor.isoWhiskerLeft (toHomotopyNerve _)
      ((IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
        eqToIso (congrArg mapHomotopyCategory (nerveOpIso_hom_comp_nerveSimplicialObject V))) ≪≫
      toHomotopyNerveIso (AsSmall.down.op ⋙ V))

/-- The functor from the homotopy category of the nerve of `E` to `E`. -/
def ofHomotopyNerve (E : Type u) [SmallCategory E] : (nerve E).HomotopyCategory ⥤ E :=
  (nerveAdjunction.counit.app (Cat.of E)).toFunctor

private theorem unit_comp_nerveMap_ofHomotopyNerve (E : Type u) [SmallCategory E] :
    nerveAdjunction.unit.app (nerve E) ≫ nerveMap (ofHomotopyNerve E) = 𝟙 (nerve E) :=
  nerveAdjunction.right_triangle_components (Cat.of E)

private theorem mk₁_homMk_edge {K : SSet.{u}} {a b : K _⦋0⦌} (e : Edge a b) :
    ComposableArrows.mk₁ (homMk (Edge.mk' e.edge)) = ComposableArrows.mk₁ (homMk e) := by
  obtain ⟨_, rfl, rfl⟩ := e
  rfl

private theorem toHomotopyNerve_comp_of_unit {E : Type u} [SmallCategory E]
    (u : nerve E ⟶ nerve (nerve E).HomotopyCategory)
    (h₀ : ∀ x : (nerve E) _⦋0⦌, nerveEquiv (u.app (op ⦋0⦌) x) = HomotopyCategory.mk x)
    (h₁ : ∀ x : (nerve E) _⦋1⦌, u.app (op ⦋1⦌) x =
      ComposableArrows.mk₁ (HomotopyCategory.homMk (Edge.mk' x)))
    (F : (nerve E).HomotopyCategory ⥤ E) (h : u ≫ nerveMap F = 𝟙 (nerve E)) :
    toHomotopyNerve E ⋙ F = 𝟭 E := by
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) (fun a b f ↦ ?_)
  · let x : (nerve E) _⦋0⦌ := nerveEquiv.symm a
    have h' : nerveEquiv ((nerveMap F).app _ (u.app _ x)) = nerveEquiv x := congrArg nerveEquiv
      (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x)
    exact (congrArg F.obj (h₀ x)).symm.trans h'
  · let x : (nerve E) _⦋1⦌ := (nerve.edgeMk f).edge
    have h' : (nerveMap F).app _ (u.app _ x) = x :=
      ConcreteCategory.congr_hom (congr_app h (op ⦋1⦌)) x
    have h'' := (congrArg ((nerveMap F).app (op ⦋1⦌))
      ((h₁ x).trans (mk₁_homMk_edge (nerve.edgeMk f)))).symm.trans h'
    exact CategoryTheory.Functor.congr_hom h'' (homOfLE (by decide : (0 : Fin 2) ≤ 1))

private theorem toHomotopyNerve_comp (E : Type u) [SmallCategory E] :
    toHomotopyNerve E ⋙ ofHomotopyNerve E = 𝟭 E :=
  toHomotopyNerve_comp_of_unit _ nerveAdjunction_unit_vertex nerveAdjunction_unit_edge _
    (unit_comp_nerveMap_ofHomotopyNerve E)

private def homotopySimplicialObjectNerveMapIso {A E : Type u} [SmallCategory A] [SmallCategory E]
    (V : SimplicialObject A) (F : A ⥤ E) :
    homotopySimplicialObject (nerveSimplicialObject V ≫ nerveMap F) ⋙ ofHomotopyNerve E ≅ V ⋙ F :=
  have h : nerveSimplicialObject V ≫ nerveMap F = nerveSimplicialObject (V ⋙ F) := rfl
  Functor.isoWhiskerRight (eqToIso (congrArg homotopySimplicialObject h) ≪≫
      homotopySimplicialObjectNerveIso (V ⋙ F)) (ofHomotopyNerve E) ≪≫
    Functor.isoWhiskerLeft (V ⋙ F) (eqToIso (toHomotopyNerve_comp E))

/-- The unit is a section. -/
theorem unit_comp_ofHomotopyNerve (D : SSet.{u}) :
    mapHomotopyCategory (nerveAdjunction.unit.app D) ⋙ ofHomotopyNerve D.HomotopyCategory =
      𝟭 _ :=
  congrArg Cat.Hom.toFunctor (nerveAdjunction.left_triangle_components D)

private theorem simplicialObjectVertexEquiv_groupObjectsMap {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ U : SimplicialObjectIn C, IsGroupObject U → IsGroupObject (U ≫ f))
    (U : (groupObjects C : SSet.{u}) _⦋0⦌) :
    simplicialObjectVertexEquiv D ((groupObjectsMap f hf).app (op ⦋0⦌) U).1 =
      simplicialObjectVertexEquiv C U.1 ≫ f := by
  have h := ConcreteCategory.congr_hom (congr_app (groupObjectsMap_ι f hf) (op ⦋0⦌)) U
  exact (congrArg (simplicialObjectVertexEquiv D) h).trans
    (simplicialObjectVertexEquiv_ihom_map f U.1)

private theorem simplicialObjectVertexEquiv_eq_nerveSimplicialObject {C : Type u} [SmallCategory C]
    (U : (groupObjects (nerve C) : SSet.{u}) _⦋0⦌) :
    simplicialObjectVertexEquiv (nerve C) U.1 = nerveSimplicialObject
      (nerveEquiv ((groupObjectsNerveIso (C := C)).inv.app (op ⦋0⦌) U)).obj := by
  let x : (nerve (IsOrdinaryGroupObject (C := C)).FullSubcategory) _⦋0⦌ :=
    (groupObjectsNerveIso (C := C)).inv.app (op ⦋0⦌) U
  have h : (groupObjectsNerveIso (C := C)).hom.app (op ⦋0⦌) x = U :=
    ConcreteCategory.congr_hom (congr_app (groupObjectsNerveIso (C := C)).inv_hom_id (op ⦋0⦌)) U
  have h' : U.1 = (ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌)
      (nerveEquiv.symm (nerveEquiv x).obj) := by
    rw [groupObjectsNerveIso_hom] at h
    refine (congrArg Subtype.val h).symm.trans ?_
    refine (ConcreteCategory.congr_hom (congr_app (groupObjectsNerveHom_ι (C := C)) (op ⦋0⦌))
      x).trans ?_
    exact congrArg ((ordinarySimplicialObjectNerveIso C).hom.app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  rw [h', simplicialObjectVertexEquiv_ordinarySimplicialObjectNerveIso_symm]

private def homotopySimplicialObjectUnitIso {D : SSet.{u}} (U : SimplicialObjectIn D) :
    homotopySimplicialObject U ≅ homotopySimplicialObject (U ≫ nerveAdjunction.unit.app D) ⋙
      ofHomotopyNerve D.HomotopyCategory :=
  Functor.isoWhiskerLeft (homotopySimplicialObject U)
      (eqToIso (unit_comp_ofHomotopyNerve D).symm) ≪≫
    Functor.isoWhiskerRight (homotopySimplicialObjectCompIso U _).symm (ofHomotopyNerve _)

attribute [local instance] smallCartesian smallUpMonoidal

/-- If the nerve is taken away, the simplicial object of `E` given by a vertex of `Grp(N(E))` has
the multiplication of the group object of `E` which corresponds to it. -/
theorem hasFaceMultiplication_groupObjectsToNerveGrp (E : Type u) [SmallCategory E]
    [CartesianMonoidalCategory E] (U : (groupObjects (nerve E) : SSet.{u}) _⦋0⦌) :
    HasFaceMultiplication
      (homotopySimplicialObject (simplicialObjectVertexEquiv (nerve E) U.1) ⋙ ofHomotopyNerve E)
      (nerveEquiv ((groupObjectsToNerveGrp E).app (op ⦋0⦌) U)).X := by
  let U₁ := (groupObjectsMap (smallNerveIso E).hom (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2)).app (op ⦋0⦌) U
  let V := nerveEquiv ((groupObjectsNerveIso (C := AsSmall.{0} E)).inv.app (op ⦋0⦌) U₁)
  let G : Grp E := nerveEquiv ((groupObjectsToNerveGrp E).app (op ⦋0⦌) U)
  let e : (barConstruction (AsSmall.{0} E)).obj ((smallUp E).mapGrp.obj G) ≅ V :=
    (smallBar E).asEquivalence.counitIso.app V
  have h : HasFaceMultiplication V.obj ((smallUp E).mapGrp.obj G).X :=
    (hasFaceMultiplication_barConstruction _).of_iso (IsOrdinaryGroupObject.ι.mapIso e.symm)
  have hV : simplicialObjectVertexEquiv (nerve E) U.1 =
      nerveSimplicialObject V.obj ≫ nerveMap (smallDown E) := by
    have h₂ := (simplicialObjectVertexEquiv_groupObjectsMap (smallNerveIso E).hom _ U).symm.trans
      (simplicialObjectVertexEquiv_eq_nerveSimplicialObject U₁)
    exact ((congrArg (· ≫ (smallNerveIso E).inv) h₂).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (simplicialObjectVertexEquiv (nerve E) U.1 ≫ ·)
        (smallNerveIso E).hom_inv_id).trans (Category.comp_id _)))).symm
  have h' : HasFaceMultiplication (V.obj ⋙ smallDown E) G.X :=
    HasFaceMultiplication.of_map (S := V.obj ⋙ smallDown E) (G := G.X) (smallUp E) h
  rw [hV]
  exact h'.of_iso (homotopySimplicialObjectNerveMapIso V.obj (smallDown E))

end Homotopy

/-! ### Eilenberg-MacLane objects of degree `1` -/

section EilenbergMacLane

variable {C : SSet.{u}} (hC : ConnectivityAmbient C)

/-- The group object of `τ≤0 C` given by the Čech nerve of an object `1 ⟶ X` of `EM_1(C)`. -/
private def discreteCechGroupObject :
    (eilenbergMacLaneObjects C 1 : SSet.{u}) ⟶
      (groupObjects (truncatedObjects 0 C : SSet.{u}) : SSet.{u}) :=
  letI := hC.quasicategory
  letI : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  letI : (eilenbergMacLaneObjects C 0 : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  letI := isIso_eilenbergMacLaneZeroToPointed hC
  eilenbergMacLaneToGroupObjects hC 0 ≫
    groupObjectsMap (eilenbergMacLaneZeroToPointed hC) (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso _) U).2) ≫
    groupObjectsForget (truncatedObjects 0 C : SSet.{u})
      (admitsFiniteColimits_op_truncatedObjects hC.admitsFiniteColimits_op 0)

private theorem discreteCechGroupObject_ι :
    letI := hC.quasicategory
    discreteCechGroupObject hC ≫ (groupObjects _).ι ≫
        (ihom (simplexCategoryNerve.{u}).op).map (truncatedObjects 0 C).ι =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 1) ≫
        (pointedObjects C).ι ≫ cechUnderlyingGroupoid C hC.hasZeroTruncationLimits := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have h : eilenbergMacLaneZeroToPointed hC ≫ pointedObjectsTarget _ ≫ (truncatedObjects 0 C).ι =
      Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects 0) ≫ pointedObjectsTarget C :=
    eilenbergMacLaneZeroToPointed_target_ι hC
  rw [← pointedCechGroupObject_ι, ← loopGroupObject_forget C _ hC.admitsFiniteColimits_op,
    Category.assoc, groupObjectsForget_ι, ← reassoc_of% eilenbergMacLaneToGroupObjects_ι hC 0,
    ← Functor.map_comp, ← h, discreteCechGroupObject]
  simp only [Category.assoc, groupObjectsForget_ι_assoc, groupObjectsMap_ι_assoc, Functor.map_comp]

variable [CartesianMonoidalCategory (discreteObjectsCategory C)]

/-- **The multiplication of `ΩX`.** Let `v : 1 ⟶ X` be an object of `EM_1(C)`. The Čech nerve of
`v` is a simplicial object `U` of `τ≤0 C`. The group `eilenbergMacLaneOneToGrp` of `v` is `U([1])`
with the multiplication given by `d₁ : U([2]) ⟶ U([1])`, where `U([2])` is the product of two copies
of `U([1])` with projections `d₀` and `d₂`. -/
theorem exists_hasFaceMultiplication_eilenbergMacLaneOneToGrp
    (v : (eilenbergMacLaneObjects C 1 : SSet.{u}) _⦋0⦌) :
    letI := hC.quasicategory
    ∃ U : SimplicialObjectIn (truncatedObjects 0 C : SSet.{u}),
      U ≫ (truncatedObjects 0 C).ι = simplicialObjectVertexEquiv C
          ((cechUnderlyingGroupoid C hC.hasZeroTruncationLimits).app (op ⦋0⦌) v.1) ∧
        HasFaceMultiplication (B := discreteObjectsCategory C) (homotopySimplicialObject U)
          (nerveEquiv ((eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) v)).X := by
  have := hC.quasicategory
  have : (truncatedObjects 0 C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let W := (discreteCechGroupObject hC).app (op ⦋0⦌) v
  let U := simplicialObjectVertexEquiv _ W.1
  refine ⟨U, ?_, ?_⟩
  · have h := ConcreteCategory.congr_hom
      (congr_app (discreteCechGroupObject_ι hC) (op ⦋0⦌)) v
    exact (simplicialObjectVertexEquiv_ihom_map (truncatedObjects 0 C).ι W.1).symm.trans
      (congrArg (simplicialObjectVertexEquiv C) h)
  · let W' := (groupObjectsMap (truncatedObjectsZeroToNerve C) (fun U ↦
      (isGroupObject_comp_iff_of_isCategoricalEquivalence
        isCategoricalEquivalence_truncatedObjectsZeroToNerve U).2)).app (op ⦋0⦌) W
    have h := hasFaceMultiplication_groupObjectsToNerveGrp (discreteObjectsCategory C) W'
    have hW : simplicialObjectVertexEquiv _ W'.1 = U ≫ truncatedObjectsZeroToNerve C :=
      simplicialObjectVertexEquiv_groupObjectsMap _ _ W
    rw [hW] at h
    have hG : (groupObjectsToNerveGrp (discreteObjectsCategory C)).app (op ⦋0⦌) W' =
        (eilenbergMacLaneOneToGrp hC).app (op ⦋0⦌) v := rfl
    rw [hG] at h
    exact h.of_iso (homotopySimplicialObjectUnitIso U)

end EilenbergMacLane

end

end HigherToposTheory
