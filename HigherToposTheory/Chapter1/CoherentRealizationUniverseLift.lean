module

public import HigherToposTheory.Chapter1.CatColimitUniverseLift
public import HigherToposTheory.Chapter1.CoherentRealization
public import HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
public import HigherToposTheory.Chapter1.GeometricRealizationUniverse
public import LeanFormalizations.Quasicategories.EnrichedJoinExtension

/-!
# Coherent realization under universe lift

`simplicialCategoryULift : SmallSimplicialCategory.{u} ⥤ SmallSimplicialCategory.{max u v}` lifts
the objects of a small simplicial category to `ULift` and every hom simplicial set along
`SSet.uliftFunctor`.

* `simplicialCategoryULift_preservesColimits`: the lift preserves small colimits. In each simplicial
  degree it is the universe lift of small categories (`degreewiseULiftIso`), which preserves small
  colimits (`Cat.uliftFunctor_preservesColimits`). Colimits of small simplicial categories are
  formed degreewise, and the degreewise categories functor is fully faithful.
* `coherentRealizationULiftIso`: coherent realization commutes with universe lift,
  `C[ULift S] ≅ ULift C[S]`, naturally in the simplicial set `S`. Both sides preserve small
  colimits and agree on the standard simplices, where both are ordinal thickenings
  (`cosimplicialThickeningULiftIso`). So both are left Kan extensions of the same functor along
  the standard simplices.

This is a tool for the large-target clause of
[HTT Remark 1.2.7.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories SimplicialThickening
open scoped Simplicial

universe v u

namespace HigherToposTheory

noncomputable section

/-- Lift the objects of a simplicial category to `ULift`, keeping the hom simplicial sets. -/
@[expose, instance_reducible]
def objULiftEnrichment (C : Type u) [EnrichedCategory SSet.{u} C] :
    EnrichedCategory SSet.{u} (ULift.{max u v} C) where
  Hom x y := x.down ⟶[SSet.{u}] y.down
  id x := eId SSet.{u} x.down
  comp x y z := eComp SSet.{u} x.down y.down z.down
  id_comp x y := e_id_comp SSet.{u} x.down y.down
  comp_id x y := e_comp_id SSet.{u} x.down y.down
  assoc w x y z := e_assoc SSet.{u} w.down x.down y.down z.down

attribute [local instance] objULiftEnrichment

/-- An enriched functor acting on lifted objects. -/
@[expose] def objULiftMap {C D : Type u} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) :
    EnrichedFunctor SSet.{u} (ULift.{max u v} C) (ULift.{max u v} D) where
  obj x := ULift.up (F.obj x.down)
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

/-- Forget the lift of the objects. -/
@[expose] def objULiftDown (C : Type u) [EnrichedCategory SSet.{u} C] :
    EnrichedFunctor SSet.{u} (ULift.{max u v} C) C where
  obj x := x.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.down y.down z.down
    simp

/-- The universe lift of a small simplicial category: objects are lifted to `ULift` and hom
simplicial sets along `SSet.uliftFunctor`. -/
abbrev simplicialCategoryULiftObj (C : SmallSimplicialCategory.{u}) :
    SmallSimplicialCategory.{max u v} :=
  EnrichedCat.of SSet.{max u v} (TransportEnrichment SSet.uliftFunctor.{v, u} (ULift.{max u v} C))

/-- The universe lift of small simplicial categories: objects are lifted to `ULift` and hom
simplicial sets along `SSet.uliftFunctor`. -/
@[expose] def simplicialCategoryULift :
    SmallSimplicialCategory.{u} ⥤ SmallSimplicialCategory.{max u v} where
  obj C := simplicialCategoryULiftObj.{v} C
  map {C D} F := enrichedFunctorTransport (C := ULift.{max u v} C) (D := ULift.{max u v} D)
    SSet.uliftFunctor.{v, u} (objULiftMap.{v} F)
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (SSet.uliftFunctor.{v, u}.map_id _))
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦
    (Category.comp_id _).trans (SSet.uliftFunctor.{v, u}.map_comp _ _))

theorem uliftFunctor_μ_app {X Y : SSet.{u}} (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v, u}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v, u}).obj Y).obj d) :
    (μ SSet.uliftFunctor.{v, u} X Y).app d ⟨a, b⟩ = ⟨⟨a.down, b.down⟩⟩ := by
  apply ULift.ext
  apply Prod.ext
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst SSet.uliftFunctor.{v, u} X Y) d) ⟨a, b⟩)
  · exact congrArg ULift.down
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd SSet.uliftFunctor.{v, u} X Y) d) ⟨a, b⟩)

theorem uliftFunctor_transport_comp_app {X Y Z : SSet.{u}} (m : X ⊗ Y ⟶ Z) (d : SimplexCategoryᵒᵖ)
    (a : ((SSet.uliftFunctor.{v, u}).obj X).obj d)
    (b : ((SSet.uliftFunctor.{v, u}).obj Y).obj d) :
    (μ SSet.uliftFunctor.{v, u} X Y ≫ SSet.uliftFunctor.{v, u}.map m).app d ⟨a, b⟩ =
      ⟨m.app d ⟨a.down, b.down⟩⟩ := by
  change (SSet.uliftFunctor.{v, u}.map m).app d ((μ SSet.uliftFunctor.{v, u} X Y).app d ⟨a, b⟩) = _
  rw [uliftFunctor_μ_app]
  rfl

theorem uliftFunctor_ε_app (d : SimplexCategoryᵒᵖ) (p : (𝟙_ SSet.{max u v}).obj d) :
    (ε SSet.uliftFunctor.{v, u}).app d p = ⟨PUnit.unit⟩ :=
  rfl

section Degreewise

variable (C : SmallSimplicialCategory.{u}) (n : SimplexCategoryᵒᵖ)

/-- In each degree, the lifted simplicial category is the lifted category. -/
@[expose] def degreeULiftFunctor :
    degreeCat (simplicialCategoryULift.{v}.obj C) n ⥤
      CatULift.{v} (degreeCat C n) where
  obj x := CatULift.up (ULift.down (show ULift.{max u v} C from x))
  map f := f
  map_id x := by
    change (ε SSet.uliftFunctor.{v, u} ≫
      SSet.uliftFunctor.{v, u}.map (eId SSet.{u} (ULift.down (show ULift.{max u v} C from x)))).app
        n PUnit.unit = _
    rw [NatTrans.comp_app, types_comp_apply, uliftFunctor_ε_app]
    rfl
  map_comp {x y z} f g := by
    change (μ SSet.uliftFunctor.{v, u} _ _ ≫ SSet.uliftFunctor.{v, u}.map (eComp SSet.{u}
      (ULift.down (show ULift.{max u v} C from x)) (ULift.down (show ULift.{max u v} C from y))
      (ULift.down (show ULift.{max u v} C from z)))).app n ⟨f, g⟩ = _
    exact uliftFunctor_transport_comp_app.{v, u} _ n f g

/-- The inverse of `degreeULiftFunctor`. -/
@[expose] def degreeULiftInverse :
    CatULift.{v} (degreeCat C n) ⥤
      degreeCat (simplicialCategoryULift.{v}.obj C) n where
  obj x := (ULift.up x.down : ULift.{max u v} C)
  map f := f
  map_id x := ((degreeULiftFunctor C n).map_id (ULift.up x.down : ULift.{max u v} C)).symm
  map_comp {x y z} f g := ((degreeULiftFunctor C n).map_comp
    (X := (ULift.up x.down : ULift.{max u v} C)) (Y := (ULift.up y.down : ULift.{max u v} C))
    (Z := (ULift.up z.down : ULift.{max u v} C)) f g).symm

/-- In each degree, the lifted simplicial category is the lifted category. -/
@[expose] def degreeULiftIso :
    (degreewiseCategories.{max u v}.obj (simplicialCategoryULift.{v}.obj C)).obj n ≅
      Cat.uliftFunctor.{v}.obj ((degreewiseCategories.{u}.obj C).obj n) where
  hom := (degreeULiftFunctor C n).toCatHom
  inv := (degreeULiftInverse C n).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

end Degreewise

/-- The degreewise categories of the lifted simplicial category are the lifted degreewise
categories. -/
@[expose] def degreewiseULiftIso :
    simplicialCategoryULift.{v, u} ⋙ degreewiseCategories.{max u v} ≅
      degreewiseCategories.{u} ⋙ (Functor.whiskeringRight _ _ _).obj Cat.uliftFunctor.{v, u} :=
  NatIso.ofComponents (fun C ↦ NatIso.ofComponents (fun n ↦ degreeULiftIso C n) (fun _ ↦ rfl))
    (fun _ ↦ rfl)

/-- The universe lift of small simplicial categories preserves small colimits. -/
instance simplicialCategoryULift_preservesColimits :
    PreservesColimitsOfSize.{u, u} simplicialCategoryULift.{v, u} where
  preservesColimitsOfShape {J} _ := ⟨fun {D} ↦ by
    have := degreewiseCategoriesFullyFaithful.{max u v}.full
    have := degreewiseCategoriesFullyFaithful.{max u v}.faithful
    have : PreservesColimit D (simplicialCategoryULift.{v, u} ⋙ degreewiseCategories.{max u v}) :=
      preservesColimit_of_natIso D degreewiseULiftIso.symm
    exact preservesColimit_of_reflects_of_preserves simplicialCategoryULift.{v, u}
      degreewiseCategories.{max u v}⟩

section Thickening

private theorem isIso_of_bijective_obj {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
    (hF : Function.Bijective F.obj) [∀ a b, IsIso (F.map a b)] : IsIso F := by
  have full (a b : A) : IsIso (F.map a b) := inferInstance
  obtain ⟨R, hR, -⟩ := existsUnique_enrichedFactor F hF.1 full (𝟙 B) fun b ↦ hF.2 b
  refine ⟨R, (existsUnique_enrichedFactor F hF.1 full F fun a ↦ ⟨a, rfl⟩).unique ?_ ?_, hR⟩
  · change (F ≫ R) ≫ F = F
    rw [Category.assoc]
    exact (congrArg (F ≫ ·) hR).trans (Category.comp_id F)
  · exact Category.id_comp F

/-- The comparison from the lift of an ordinal thickening to the ordinal thickening in the larger
universe. -/
@[expose] def cosimplicialThickeningULiftHom (n : SimplexCategory) :
    simplicialCategoryULift.{v, u}.obj (cosimplicialThickening.{u}.obj n) ⟶
      cosimplicialThickening.{max u v}.obj n :=
  EnrichedFunctor.comp SSet.{max u v}
    (enrichedFunctorTransport (C := ULift.{max u v} (cosimplicialThickening.{u}.obj n))
      (D := cosimplicialThickening.{u}.obj n) SSet.uliftFunctor.{v, u} (objULiftDown.{v} _))
    (uliftOrdinalEnrichedFunctor.{u, v} n.len)

instance (n : SimplexCategory) : IsIso (cosimplicialThickeningULiftHom.{v, u} n) := by
  have (a b : simplicialCategoryULift.{v, u}.obj (cosimplicialThickening.{u}.obj n)) :
      IsIso ((cosimplicialThickeningULiftHom.{v, u} n).map a b) := by
    change IsIso ((SSet.uliftFunctor.{v, u}).map (𝟙 _) ≫ (uliftOrdinalHomIso.{u, v} n.len _ _).hom)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    infer_instance
  refine isIso_of_bijective_obj _ ⟨?_, ?_⟩
  · rintro ⟨⟨⟨i⟩⟩⟩ ⟨⟨⟨j⟩⟩⟩ h
    have h' : i = j := congrArg (fun x : SimplicialThickening (ULift.{max u v} (Fin (n.len + 1))) ↦
      x.as.down) h
    subst h'
    rfl
  · rintro ⟨⟨i⟩⟩
    exact ⟨(ULift.up (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (n.len + 1)))) :
      ULift.{max u v} _), rfl⟩

/-- The universe lift of the ordinal thickenings is the ordinal thickening in the larger
universe, naturally in the standard simplex. -/
@[expose] def cosimplicialThickeningULiftIso :
    cosimplicialThickening.{u} ⋙ simplicialCategoryULift.{v, u} ≅
      cosimplicialThickening.{max u v} :=
  NatIso.ofComponents (fun n ↦ asIso (cosimplicialThickeningULiftHom.{v, u} n)) (by
    intro n m f
    change (enrichedFunctorTransport SSet.uliftFunctor.{v, u} (objULiftMap.{v} _)).comp _
        (cosimplicialThickeningULiftHom.{v, u} m) =
      (cosimplicialThickeningULiftHom.{v, u} n).comp _ (SimplicialThickening.functor _)
    refine EnrichedFunctor.ext SSet.{max u v} (fun ⟨⟨⟨_⟩⟩⟩ ↦ rfl) fun x y ↦ ?_
    obtain ⟨⟨⟨i⟩⟩⟩ := x
    obtain ⟨⟨⟨j⟩⟩⟩ := y
    have key := uliftOrdinalHomIso_naturality.{u, v} f i j
    change (SSet.uliftFunctor.{v, u}.map _ ≫ SSet.uliftFunctor.{v, u}.map (𝟙 _) ≫ _) ≫ eqToHom rfl =
      (SSet.uliftFunctor.{v, u}.map (𝟙 _) ≫ _) ≫ _
    rw [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (key.trans (congrArg (· ≫ _) (Category.id_comp _).symm)))

end Thickening

section Realization

instance : PreservesColimitsOfSize.{0, u} simplicialCategoryULift.{v, u} :=
  preservesColimitsOfSize_shrink.{u, u, 0, u} _

-- Yoneda density in the source universe, for a target category with larger hom types, as in
-- `HigherToposTheory.Chapter1.GeometricRealizationUniverse`.
private theorem isLeftKanExtension_stdSimplex_of_preservesColimits
    {L : SSet.{u} ⥤ SmallSimplicialCategory.{max u v}}
    {A : SimplexCategory ⥤ SmallSimplicialCategory.{max u v}}
    (e : SSet.stdSimplex.{u} ⋙ L ≅ A) [PreservesColimitsOfSize.{0, u} L] :
    L.IsLeftKanExtension e.inv := by
  refine Functor.LeftExtension.IsPointwiseLeftKanExtension.isLeftKanExtension
    (E := Functor.LeftExtension.mk _ e.inv) (fun P ↦ ?_)
  refine (IsColimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft _ e.symm ≪≫ (Functor.associator _ _ _).symm)
    ((Functor.LeftExtension.mk L e.inv).coconeAt P)
    (L.mapCocone ((Functor.LeftExtension.mk (𝟭 SSet.{u})
      SSet.stdSimplex.rightUnitor.inv).coconeAt P))
    (Cocone.ext (Iso.refl _))).symm (isColimitOfPreserves L (denseAtUliftYoneda.{u} P))

private abbrev liftedRealization : SSet.{u} ⥤ SmallSimplicialCategory.{max u v} :=
  coherentRealization.{u} ⋙ simplicialCategoryULift.{v, u}

private abbrev realizedLift : SSet.{u} ⥤ SmallSimplicialCategory.{max u v} :=
  SSet.uliftFunctor.{v, u} ⋙ coherentRealization.{max u v}

private def liftedRealizationSimplex :
    SSet.stdSimplex.{u} ⋙ liftedRealization.{v, u} ≅ cosimplicialThickening.{max u v} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight coherentRealizationStdSimplexIso.{u} _ ≪≫
      cosimplicialThickeningULiftIso.{v, u}

private def realizedLiftSimplex :
    SSet.stdSimplex.{u} ⋙ realizedLift.{v, u} ≅ cosimplicialThickening.{max u v} :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight stdSimplexULiftIso.{u, v} _ ≪≫
      coherentRealizationStdSimplexIso.{max u v}

private instance : PreservesColimitsOfSize.{0, u} liftedRealization.{v, u} := by
  have : PreservesColimitsOfSize.{0, u} coherentRealization.{u} :=
    preservesColimitsOfSize_shrink.{u, u, 0, u} _
  infer_instance

private instance : PreservesColimitsOfSize.{0, u} realizedLift.{v, u} := by
  have : PreservesColimitsOfSize.{0, u} (SSet.uliftFunctor.{v, u}) :=
    preservesColimitsOfSize_shrink.{u, u, 0, u} _
  have : PreservesColimitsOfSize.{0, u} coherentRealization.{max u v} :=
    preservesColimitsOfSize_shrink.{u, max u v, 0, max u v} _
  infer_instance

/-- **Coherent realization commutes with universe lift**: `C[ULift S] ≅ ULift C[S]`, naturally in
the simplicial set `S`. -/
def coherentRealizationULiftIso :
    SSet.uliftFunctor.{v, u} ⋙ coherentRealization.{max u v} ≅
      coherentRealization.{u} ⋙ simplicialCategoryULift.{v, u} :=
  letI : realizedLift.{v, u}.IsLeftKanExtension realizedLiftSimplex.{v, u}.inv :=
    isLeftKanExtension_stdSimplex_of_preservesColimits realizedLiftSimplex.{v, u}
  letI : liftedRealization.{v, u}.IsLeftKanExtension liftedRealizationSimplex.{v, u}.inv :=
    isLeftKanExtension_stdSimplex_of_preservesColimits liftedRealizationSimplex.{v, u}
  Functor.leftKanExtensionUniqueOfIso _ realizedLiftSimplex.{v, u}.inv (Iso.refl _) _
    liftedRealizationSimplex.{v, u}.inv

end Realization

end

end HigherToposTheory
