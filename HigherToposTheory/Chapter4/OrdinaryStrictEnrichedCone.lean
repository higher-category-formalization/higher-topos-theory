module

public import HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone
public import HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.StrictEnrichedConeNerve
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams

/-!
# Ordinary cones as strict enriched cones on the discrete index

The actual left cone of an ordinary diagram is the restriction of the
strict enriched cone with the same legs. To compare the joined maps we first
use the universal ordinary cone in the discretely enriched left join, then
postcompose by the enriched ordinary cone extension.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {I C D : Type u} [SmallCategory I] [SmallCategory C] [SimplicialCategory C]
  [SmallCategory D] [SimplicialCategory D]

/-- The ordinary cone gives the original apex and leg points as a strict
simplicial cone on the discretely enriched index. -/
@[expose] def ordinaryStrictCone {F : I ⥤ C} (c : Cone F) :
    StrictEnrichedCone (discreteIndexEnriched F) where
  pt := c.pt
  leg x := eHomEquiv SSet.{u} (c.π.app x)
  compatibility x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    have h := congrArg (eHomEquiv SSet.{u}) (c.w f)
    rw [eHomEquiv_comp] at h
    exact ConcreteCategory.congr_hom (congr_app h d) PUnit.unit

@[simp] theorem ordinaryStrictCone_pt {F : I ⥤ C} (c : Cone F) :
    (ordinaryStrictCone c).pt = c.pt := rfl

theorem ordinaryStrictCone_leg {F : I ⥤ C} (c : Cone F) (x : I) :
    (ordinaryStrictCone c).leg x = eHomEquiv SSet.{u} (c.π.app x) := rfl

/-- Nerves respect postcomposition of an enriched cone and all its leg points. -/
private theorem strictCone_postcompose {B : Type u} [SmallCategory B] [SimplicialCategory B]
    {F : EnrichedFunctor SSet.{u} B C} (c : StrictEnrichedCone F)
    (G : EnrichedFunctor SSet.{u} C D) :
    ∃ d : StrictEnrichedCone (F.comp SSet.{u} G), d.pt = G.obj c.pt ∧
      (∀ x, HEq (d.leg x) (c.leg x ≫ G.map c.pt (F.obj x))) ∧
      d.nerve = c.nerve ≫ SimplicialNerve.map G := by
  let g := StrictEnrichedCone.oppositeDiagram G
  let d : StrictEnrichedCone (F.comp SSet.{u} G) := {
    pt := G.obj c.pt
    leg := fun x ↦ c.leg x ≫ G.map c.pt (F.obj x)
    compatibility := fun x y ↦ by
      change ((c.leg x ≫ G.map c.pt (F.obj x)) ⊗ₘ (F.map x y ≫ G.map (F.obj x) (F.obj y))) ≫
        eComp SSet.{u} (G.obj c.pt) (G.obj (F.obj x)) (G.obj (F.obj y)) = _
      rw [← tensorHom_comp_tensorHom_assoc, ← G.map_comp, ← Category.assoc, c.compatibility,
        Category.assoc]
      }
  refine ⟨d, rfl, fun _ ↦ HEq.rfl, ?_⟩
  have h : d.opposite = c.opposite.postcompose g := rfl
  unfold StrictEnrichedCone.nerve
  rw [h, StrictEnrichedCocone.nerve_postcompose, oppositeCoconeDiagram_postcomp,
    Category.assoc, Category.assoc, Category.assoc,
    StrictEnrichedCone.nerveDoubleOpposite_naturality]

private theorem strictCone_nerve_congr {B : Type u} [SmallCategory B] [SimplicialCategory B]
    {F G : EnrichedFunctor SSet.{u} B C} (h : F = G)
    (c : StrictEnrichedCone F) (d : StrictEnrichedCone G)
    (hp : c.pt = d.pt) (hl : ∀ x, HEq (c.leg x) (d.leg x)) : c.nerve = d.nerve := by
  subst G
  cases c
  cases d
  cases hp
  have hleg := funext fun x ↦ eq_of_heq (hl x)
  cases hleg
  rfl

private abbrev Pt := ULift.{u} (Fin 1)
private abbrev J (I : Type u) [SmallCategory I] := Join Pt I

private def discreteObjects (B : Type u) [SmallCategory B] : B ⥤ DiscreteSimplicialIndex B :=
  DiscreteIndex.forget (EnrichedFunctor.id SSet.{u} (DiscreteSimplicialIndex B))

private theorem discreteObjects_map_point {B : Type u} [SmallCategory B] {x y : B} (f : x ⟶ y) :
    eHomEquiv SSet.{u} ((discreteObjects B).map f) = DiscreteIndex.point f := by
  exact (Equiv.apply_symm_apply _ _).trans (Category.comp_id _)

private theorem enrich_comp {B L : Type u} [SmallCategory B] [SmallCategory L]
    (F : B ⥤ L) (G : L ⥤ C) :
    (discreteIndexEnriched (F ⋙ discreteObjects L)).comp SSet.{u} (discreteIndexEnriched G) =
      discreteIndexEnriched (F ⋙ G) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
  change (_ ≫ _) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply DiscreteIndex.point_ext
  intro f
  rw [← Category.assoc]
  have h : DiscreteIndex.point f ≫ (discreteIndexEnriched (F ⋙ discreteObjects L)).map x y =
      DiscreteIndex.point (F.map f) := by
    exact discreteObjects_map_point (F.map f)
  rw [h]
  rfl

private def universalCone (I : Type u) [SmallCategory I] :
    Cone (Join.inclRight Pt I ⋙ discreteObjects (J I)) where
  pt := Join.left (ULift.up 0 : Pt)
  π :=
    { app := fun i ↦ (discreteObjects (J I)).map (Join.edge (ULift.up 0 : Pt) i)
      naturality := fun i j f ↦ by
        change 𝟙 _ ≫ _ = _ ≫ (discreteObjects (J I)).map _
        rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
        apply congrArg (discreteObjects (J I)).map
        exact Subsingleton.elim (α := (Join.left (ULift.up 0 : Pt) ⟶ Join.right j : Type u)) _ _ }

/-- The ordinary left join presents the simplicial left cone on the ordinary nerve. -/
def ordinaryLeftConeNerveIso (I : Type u) [SmallCategory I] :
    nerve (Join (ULift.{u} (Fin 1)) I) ≅ simplicialLeftCone (nerve I) :=
  ordinaryLeftConeIso I

private theorem ordinaryLeftConeIso_inv_apex :
    simplicialLeftConePoint.app (nerve I) ≫ (ordinaryLeftConeIso I).inv =
      SSet.const (nerveEquiv.symm (Join.left (ULift.up 0 : Pt) : J I)) := by
  change simplicialJoinInl Δ[0] (nerve I) ≫
    (simplicialJoinBifunctor.map ((stdSimplex.isoNerve 0).hom ×ₘ 𝟙 (nerve I)) ≫
      (nerveJoinIso Pt I).inv) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rw [show simplicialJoinInl (nerve Pt) (nerve I) ≫ (nerveJoinIso Pt I).inv = _ from
    nerveJoinIso_inl Pt I]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  apply (nerveEquiv (C := J I)).injective
  rfl

private theorem ordinaryLeftConeIso_inv_base :
    simplicialLeftConeDiagram.app (nerve I) ≫ (ordinaryLeftConeIso I).inv =
      nerveMap (Join.inclRight Pt I) := by
  rw [← ordinaryLeftConeIso_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem universalCone_nerve :
    simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫ (ordinaryStrictCone (universalCone I)).nerve =
      (ordinaryLeftConeIso I).inv ≫ discreteIndexNerveMap (J I) := by
  let e := discreteSimplicialNerveIso (J I)
  let q := simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫
    (ordinaryStrictCone (universalCone I)).nerve
  have hdiagram : (discreteIndexEnriched (Join.inclRight Pt I ⋙ discreteObjects (J I))) =
      discreteSimplicialMap (Join.inclRight Pt I).toCatHom := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) fun x y ↦ ?_
    rw [eqToHom_refl, Category.comp_id]
    apply DiscreteIndex.point_ext
    intro f
    exact discreteObjects_map_point ((Join.inclRight Pt I).map f)
  have hbase : simplicialLeftConeDiagram.app (nerve I) ≫ q =
      nerveMap (Join.inclRight Pt I) ≫ e.hom := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc,
      StrictEnrichedCone.nerve_base, hdiagram]
    exact (nerveToDiscreteSimplicialNerve_naturality _).symm
  have hapex : simplicialLeftConePoint.app (nerve I) ≫ q =
      SSet.const (nerveEquiv.symm (Join.left (ULift.up 0 : Pt) : J I)) ≫ e.hom := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Category.assoc,
      CategoryTheory.Functor.const_obj_map]
    refine (Category.id_comp _).trans ?_
    rw [StrictEnrichedCone.nerve_apex]
    apply SSet.yonedaEquiv.injective
    apply (simplicialNerveVertexEquiv _).injective
    rfl
  have hf : (ordinaryLeftConeIso I).hom ≫ q ≫ e.inv = 𝟙 (nerve (J I)) := by
    let ff := nerveFunctor.fullyfaithful.{u}
    let f := ff.preimage (X := Cat.of (J I)) (Y := Cat.of (J I))
      ((ordinaryLeftConeIso I).hom ≫ q ≫ e.inv)
    have hf : nerveMap f.toFunctor = (ordinaryLeftConeIso I).hom ≫ q ≫ e.inv :=
      ff.map_preimage _
    have hr : Join.inclRight Pt I ⋙ f.toFunctor = Join.inclRight Pt I := by
      apply congrArg (@Cat.Hom.toFunctor (Cat.of I) (Cat.of (J I)))
      refine ff.map_injective ?_
      change nerveMap (Join.inclRight Pt I) ≫ nerveMap f.toFunctor = nerveMap (Join.inclRight Pt I)
      rw [hf, ← Category.assoc, ordinaryLeftConeIso_base, ← Category.assoc, hbase, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hp : f.toFunctor.obj (Join.left (ULift.up 0 : Pt)) = Join.left (ULift.up 0 : Pt) := by
      have h : SSet.const (X := Δ[0]) (nerveEquiv.symm (Join.left (ULift.up 0 : Pt) : J I)) ≫
          nerveMap f.toFunctor = SSet.const (nerveEquiv.symm (Join.left (ULift.up 0 : Pt) : J I)) := by
        rw [hf, ← ordinaryLeftConeIso_inv_apex, Category.assoc, Iso.inv_hom_id_assoc,
          ← Category.assoc, hapex, Category.assoc, Iso.hom_inv_id, Category.comp_id,
          ordinaryLeftConeIso_inv_apex]
      exact congrArg (fun g ↦ nerveEquiv (SSet.yonedaEquiv g)) h
    have ht : f.toFunctor = 𝟭 _ := by
      let hobj : ∀ x, f.toFunctor.obj x = x := fun x ↦ match x with
        | .left p => by simpa only [Subsingleton.elim p (ULift.up 0 : Pt)] using hp
        | .right i => CategoryTheory.Functor.congr_obj hr i
      refine CategoryTheory.Functor.ext hobj fun x y g ↦ ?_
      induction g using Join.homInduction with
      | left x y g =>
        have h : x = y := Subsingleton.elim _ _
        subst y
        have hg : g = 𝟙 x := Subsingleton.elim _ _
        subst g
        simp
      | right x y g => exact CategoryTheory.Functor.congr_hom hr g
      | edge x y =>
        change _ = eqToHom (hobj _) ≫ _ ≫ eqToHom (hobj _).symm
        have hs : Subsingleton (f.toFunctor.obj (.left x) ⟶ f.toFunctor.obj (.right y)) := by
          rw [hobj (.left x), hobj (.right y)]
          exact ⟨fun a b ↦ Subsingleton.elim (α := (Join.left x ⟶ Join.right y : Type u)) a b⟩
        exact Subsingleton.elim _ _
    rw [← hf, ht]
    rfl
  apply (cancel_epi (ordinaryLeftConeIso I).hom).1
  apply (cancel_mono e.inv).1
  rw [Category.assoc _ q, hf, Iso.hom_inv_id_assoc]
  exact e.hom_inv_id.symm

/-- The coherent nerve of the strict enriched cone on the original ordinary
legs, restricted to the ordinary index, is the nerve of its left extension. -/
theorem ordinaryStrictCone_nerve {F : I ⥤ C} (c : Cone F) :
    simplicialLeftConeFunctor.map (discreteIndexNerveMap I) ≫ (ordinaryStrictCone c).nerve =
      (ordinaryLeftConeNerveIso I).inv ≫ nerveMap (ordinaryLeftConeExtension c) ≫
        ordinaryToSimplicialNerve C := by
  let G := ordinaryLeftConeExtension c
  obtain ⟨d, hp, hl, hd⟩ := strictCone_postcompose (ordinaryStrictCone (universalCone I))
    (discreteIndexEnriched G)
  have h : d.nerve = (ordinaryStrictCone c).nerve := by
    apply strictCone_nerve_congr (enrich_comp (Join.inclRight Pt I) G) d (ordinaryStrictCone c) hp
    intro x
    refine (hl x).trans ?_
    change HEq ((eHomEquiv SSet.{u} ((discreteObjects (J I)).map (Join.edge (ULift.up 0 : Pt) x))) ≫
      (discreteIndexEnriched G).map _ _) (eHomEquiv SSet.{u} (c.π.app x))
    rw [discreteObjects_map_point]
    rfl
  rw [← h, hd, ← Category.assoc, universalCone_nerve, Category.assoc]
  change (ordinaryLeftConeNerveIso I).inv ≫ _ = _
  congr 1
  ext n σ
  exact discreteNerveChain_comp_enriched G σ

end

end HigherToposTheory
