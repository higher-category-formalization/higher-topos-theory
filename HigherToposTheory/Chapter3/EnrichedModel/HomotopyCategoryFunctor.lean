module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Quotient

/-!
# Functors on homotopy categories induced by morphisms of `hCat_S`

[HTT Proposition A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911), April
2017, printed p. 893, speaks of the functor `hC ⟶ hD` induced by a homotopy class of
functors, that is, by a morphism `C ⟶ D` in the homotopy category `hCat_S` of enriched
categories. Such a functor is defined up to natural isomorphism.

Sending an enriched category to its homotopy category gives a functor to the category of
categories and natural isomorphism classes of functors. It inverts the weak equivalences
of enriched categories, so it extends to `hCat_S`. For a morphism `φ : C ⟶ D` of
`hCat_S`, `inducedHoFunctor hW φ : hC ⥤ hD` is a representative of the resulting class.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe v w u

section CategoriesUpToIsomorphism

/-- Two functors are related if they are naturally isomorphic. -/
def natIsoRel : HomRel Cat.{v, w} := fun _ _ F G ↦ Nonempty (F.toFunctor ≅ G.toFunctor)

instance : Congruence natIsoRel.{v, w} where
  equivalence :=
    { refl := fun _ ↦ ⟨Iso.refl _⟩
      symm := fun ⟨a⟩ ↦ ⟨a.symm⟩
      trans := fun ⟨a⟩ ⟨b⟩ ↦ ⟨a ≪≫ b⟩ }
  comp_left F _ _ := fun ⟨a⟩ ↦ ⟨Functor.isoWhiskerLeft F.toFunctor a⟩
  comp_right G := fun ⟨a⟩ ↦ ⟨Functor.isoWhiskerRight a G.toFunctor⟩

/-- The passage from functors to natural isomorphism classes of functors. -/
abbrev natIsoClass : Cat.{v, w} ⥤ Quotient natIsoRel.{v, w} := Quotient.functor natIsoRel

theorem natIsoClass_map_eq_iff {C D : Cat.{v, w}} (F G : C ⟶ D) :
    natIsoClass.map F = natIsoClass.map G ↔ Nonempty (F.toFunctor ≅ G.toFunctor) :=
  Quotient.functor_map_eq_iff natIsoRel F G

theorem isIso_natIsoClass_map {C D : Cat.{v, w}} (F : C ⟶ D) [F.toFunctor.IsEquivalence] :
    IsIso (natIsoClass.map F) := by
  let G : D ⟶ C := F.toFunctor.inv.toCatHom
  refine ⟨natIsoClass.map G, ?_, ?_⟩
  · rw [← natIsoClass.map_comp, ← natIsoClass.map_id, natIsoClass_map_eq_iff]
    exact ⟨F.toFunctor.asEquivalence.unitIso.symm⟩
  · rw [← natIsoClass.map_comp, ← natIsoClass.map_id, natIsoClass_map_eq_iff]
    exact ⟨F.toFunctor.asEquivalence.counitIso⟩

end CategoriesUpToIsomorphism

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [(weakEquivalences V).IsMonoidal]

/-- The homotopy category `hC` of an enriched category. -/
abbrev enrichedHo (C : EnrichedCat.{w,u,w} V) : Type w :=
  ForgetEnrichment (localizedBase V) (TransportEnrichment (homotopyBase V) C)

theorem forgetHo_id (C : EnrichedCat.{w,u,w} V) : forgetHo (𝟙 C) = 𝟭 (enrichedHo C) :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    let L := homotopyBase V
    let x : TransportEnrichment L C := ForgetEnrichment.to (localizedBase V) X
    let y : TransportEnrichment L C := ForgetEnrichment.to (localizedBase V) Y
    let k : 𝟙_ (localizedBase V) ⟶ (x ⟶[localizedBase V] y) := ForgetEnrichment.homTo _ f
    change ForgetEnrichment.homOf (localizedBase V) (X := x) (Y := y)
      (k ≫ L.map ((𝟙 C : C ⟶ C).map x y)) = f
    have h : L.map ((𝟙 C : C ⟶ C).map x y) = 𝟙 _ := L.map_id _
    rw (config := {transparency := .default}) [h, Category.comp_id]
    exact ForgetEnrichment.homOf_homTo _ f

theorem forgetHo_comp {C D E : EnrichedCat.{w,u,w} V} (F : C ⟶ D) (G : D ⟶ E) :
    forgetHo (F ≫ G) = forgetHo F ⋙ forgetHo G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    let L := homotopyBase V
    let x : TransportEnrichment L C := ForgetEnrichment.to (localizedBase V) X
    let y : TransportEnrichment L C := ForgetEnrichment.to (localizedBase V) Y
    let k : 𝟙_ (localizedBase V) ⟶ (x ⟶[localizedBase V] y) := ForgetEnrichment.homTo _ f
    let x' : TransportEnrichment L E := G.obj (F.obj x)
    let y' : TransportEnrichment L E := G.obj (F.obj y)
    have h : L.map ((F ≫ G).map x y) = L.map (F.map x y) ≫ L.map (G.map (F.obj x) (F.obj y)) :=
      L.map_comp (F.map x y) (G.map (F.obj x) (F.obj y))
    change ForgetEnrichment.homOf (localizedBase V) (X := x') (Y := y')
        (k ≫ L.map ((F ≫ G).map x y)) =
      ForgetEnrichment.homOf (localizedBase V) (X := x') (Y := y')
        ((k ≫ L.map (F.map x y)) ≫ L.map (G.map (F.obj x) (F.obj y)))
    rw (config := {transparency := .default}) [h, Category.assoc]
    rfl

variable (V) in
/-- The functor `C ↦ hC` from enriched categories to categories. -/
def enrichedHoFunctor : EnrichedCat.{w,u,w} V ⥤ Cat.{max u w, w} where
  obj C := Cat.of (enrichedHo C)
  map F := (forgetHo F).toCatHom
  map_id C := Cat.Hom.ext (forgetHo_id C)
  map_comp F G := Cat.Hom.ext (forgetHo_comp F G)

theorem isEquivalence_forgetHo {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    (hF : enrichedWeakEquivalences V F) : (forgetHo F).IsEquivalence := by
  let h : (forgetHo F).FullyFaithful := underlyingFullyFaithful (transport (homotopyBase V) F)
    (fun x y ↦ Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      ((weakEquivalence_iff _).1 (hF.1 x y)))
  exact { full := h.full, faithful := h.faithful, essSurj := hF.2 }

variable [ModelCategory (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)

variable (V) in
/-- The homotopy category `hCat_S` of enriched categories: the localization of the
category of enriched categories at the weak equivalences. -/
abbrev HoEnrichedCat := (weakEquivalences (EnrichedCat.{w,u,w} V)).Localization

variable (V) in
/-- The localization functor from enriched categories to `hCat_S`. -/
abbrev toHoEnrichedCat : EnrichedCat.{w,u,w} V ⥤ HoEnrichedCat V :=
  (weakEquivalences (EnrichedCat.{w,u,w} V)).Q

include hW in
theorem enrichedHoFunctor_inverts :
    (weakEquivalences (EnrichedCat.{w,u,w} V)).IsInvertedBy (enrichedHoFunctor V ⋙ natIsoClass) :=
  fun _ _ F hF ↦
    have : ((enrichedHoFunctor V).map F).toFunctor.IsEquivalence :=
      isEquivalence_forgetHo F (hW ▸ hF)
    isIso_natIsoClass_map _

/-- The functor `C ↦ hC` on `hCat_S`, with values in categories and natural isomorphism
classes of functors. -/
def hoEnrichedCatFunctor : HoEnrichedCat V ⥤ Quotient natIsoRel.{max u w, w} :=
  Localization.Construction.lift _ (enrichedHoFunctor_inverts hW)

/-- A functor `hC ⥤ hD` induced by a morphism `C ⟶ D` of `hCat_S`. It is chosen in its
natural isomorphism class, see `inducedHoFunctor_spec`. -/
def inducedHoFunctor {C D : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj C ⟶ (toHoEnrichedCat V).obj D) : enrichedHo C ⥤ enrichedHo D :=
  (natIsoClass.map_surjective (X := (enrichedHoFunctor V).obj C)
    (Y := (enrichedHoFunctor V).obj D) ((hoEnrichedCatFunctor hW).map φ)).choose.toFunctor

theorem inducedHoFunctor_spec {C D : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj C ⟶ (toHoEnrichedCat V).obj D) :
    natIsoClass.map (inducedHoFunctor hW φ).toCatHom = (hoEnrichedCatFunctor hW).map φ :=
  (natIsoClass.map_surjective (X := (enrichedHoFunctor V).obj C)
    (Y := (enrichedHoFunctor V).obj D) ((hoEnrichedCatFunctor hW).map φ)).choose_spec

/-- The class of an actual enriched functor `F` induces the functor `hF`. -/
theorem inducedHoFunctor_map {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) :
    Nonempty (inducedHoFunctor hW ((toHoEnrichedCat V).map F) ≅ forgetHo F) := by
  refine (natIsoClass_map_eq_iff (inducedHoFunctor hW _).toCatHom
    ((enrichedHoFunctor V).map F)).1 ((inducedHoFunctor_spec hW _).trans ?_)
  have h := Functor.congr_hom
    (Localization.Construction.fac _ (enrichedHoFunctor_inverts (V := V) hW)) F
  exact h.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- The induced functors are compatible with composition in `hCat_S`. -/
theorem inducedHoFunctor_comp {C D E : EnrichedCat.{w,u,w} V}
    (φ : (toHoEnrichedCat V).obj C ⟶ (toHoEnrichedCat V).obj D)
    (χ : (toHoEnrichedCat V).obj D ⟶ (toHoEnrichedCat V).obj E) :
    Nonempty (inducedHoFunctor hW (φ ≫ χ) ≅ inducedHoFunctor hW φ ⋙ inducedHoFunctor hW χ) := by
  refine (natIsoClass_map_eq_iff (inducedHoFunctor hW _).toCatHom
    ((inducedHoFunctor hW φ).toCatHom ≫ (inducedHoFunctor hW χ).toCatHom)).1 ?_
  rw [natIsoClass.map_comp, inducedHoFunctor_spec, inducedHoFunctor_spec, inducedHoFunctor_spec]
  exact (hoEnrichedCatFunctor hW).map_comp φ χ

end

end HigherToposTheory.EnrichedModel
