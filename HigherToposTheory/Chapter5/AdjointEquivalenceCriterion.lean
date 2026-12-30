module

public import HigherToposTheory.Chapter5.AdjunctionEquivalences

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter5.AdjunctionUnit
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all LeanFormalizations.Quasicategories.EnrichedEquivalence

/-!
# Adjoint functors which are equivalences on homotopy categories

A functor between ∞-categories which induces an equivalence of homotopy categories need not be an
equivalence. This file shows that it is one if it has a right adjoint. Let `f ⊣ g` be an adjunction
of ∞-categories with unit `η`, in the sense of HTT Proposition 5.2.2.8 (April 2017), and suppose
that `hf` is an equivalence. Then all components of `η` are invertible, so `f ≫ g` is an equivalence
on mapping spaces. Since `g` is an equivalence on the mapping spaces out of the image of `f`, the
functor `f` is fully faithful.

## Main results

- `IsQuasicategoryLeftAdjoint.categoricalEquivalences_left`: if `f ⊣ g` and `hf` is an equivalence
  of categories, then `f` is a categorical equivalence.
- `IsQuasicategoryLeftAdjoint.isUnit_of_bijective_component_comp`: if `f ⊣ g`, then a transformation
  `𝟙 ⟶ f ≫ g` is a unit as soon as its components are universal in the homotopy category.
- `areHomotopic_of_forall_isIso`: two functors with a natural transformation whose components are
  invertible are homotopic.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "H" => SimplicialGeometricHomotopyCategory
local notation "Q" => toSimplicialGeometricHomotopyCategory
local notation "preHom" => eHomWhiskerRight H
local notation "postHom" => eHomWhiskerLeft H
local notation "ho" => SSet.HomotopyCategory.homMk

variable {A C D : SSet.{u}}

private abbrev mapHom (f : A ⟶ C) (x y : A _⦋0⦌) :=
  homotopyHomMap f (x := x) (y := y) rfl rfl

private theorem mapHom_comp (f : A ⟶ C) (g : C ⟶ D) (x y : A _⦋0⦌) :
    mapHom f x y ≫ mapHom g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) = mapHom (f ≫ g) x y :=
  homotopyHomMap_comp f g _ rfl rfl rfl rfl rfl rfl rfl

private def homEnrichedEquiv (x y : C _⦋0⦌) :
    (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) ≃ (eVertex C x ⟶ eVertex C y) :=
  (hoToForgetEnrichmentFF C).homEquiv.trans
    (Iso.homCongr (eqToIso (hoToForgetEnrichment_obj x)) (eqToIso (hoToForgetEnrichment_obj y)))

private theorem homEnrichedEquiv_homMk {x y : C _⦋0⦌} (e : Edge x y) :
    homEnrichedEquiv x y (ho e) = eEdge e := by
  rw [eEdge_eq]
  rfl

private theorem homEnrichedEquiv_comp {x y z : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    (ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk z) :
    homEnrichedEquiv x z (φ ≫ ψ) = homEnrichedEquiv x y φ ≫ homEnrichedEquiv y z ψ :=
  (congrArg (Iso.homCongr _ _) ((hoToForgetEnrichment C).map_comp φ ψ)).trans
    (Iso.homCongr_comp _ _ _ _ _)

private theorem homEnrichedEquiv_map [C.Quasicategory] (f : C ⟶ D) {x y : C _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ForgetEnrichment.homTo H (homEnrichedEquiv x y φ) ≫ mapHom f x y =
      ForgetEnrichment.homTo H (homEnrichedEquiv (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
        ((mapHomotopyCategory f).map φ)) := by
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ
  let e' : Edge x y := e
  exact (congrArg (fun a ↦ ForgetEnrichment.homTo H a ≫ mapHom f x y)
    (homEnrichedEquiv_homMk e')).trans ((homotopyEnrichmentEdge_map f e').trans
      (congrArg (ForgetEnrichment.homTo H) (homEnrichedEquiv_homMk (e'.map f))).symm)

private theorem homTo_comp_eq_postHom {E : Type u} [EnrichedCategory H E]
    {a b c : ForgetEnrichment H E} (φ : a ⟶ b) (e : b ⟶ c) :
    ForgetEnrichment.homTo H (φ ≫ e) = ForgetEnrichment.homTo H φ ≫ postHom a e := by
  change eHomEquiv H (φ ≫ e) = eHomEquiv H φ ≫ (ρ_ _).inv ≫ _ ◁ eHomEquiv H e ≫ _
  rw [eHomEquiv_comp, rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
    unitors_inv_equal]
  rfl

section

variable [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

omit [C.Quasicategory] [D.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem postHom_component (η : AdjunctionUnitTransformation f g) (x y : C _⦋0⦌) :
    postHom (eVertex C x) (eEdge (η.component y)) =
      mapHom f x y ≫ η.geometricHomMap x (f.app (op ⦋0⦌) y) := by
  refine (preHom_naturality η x y).trans ?_
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc]
  exact congrArg (· ≫ _) (mapHom_comp f g x y).symm

private theorem bijective_comp_component (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    [(mapHomotopyCategory f).Full] [(mapHomotopyCategory f).Faithful] (x y : C _⦋0⦌) :
    Function.Bijective fun φ : eVertex C x ⟶ eVertex C y ↦ φ ≫ eEdge (η.component y) := by
  let fx := f.app (op ⦋0⦌) x
  let fy := f.app (op ⦋0⦌) y
  let k := η.geometricHomMap x fy
  have : IsIso k := η.isIso_geometricHomMap hη x fy
  let F := mapHomotopyCategory f
  let E := (homEnrichedEquiv x y).symm.trans
    ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (homEnrichedEquiv fx fy))
  have key (φ : eVertex C x ⟶ eVertex C y) :
      ForgetEnrichment.homTo H (φ ≫ eEdge (η.component y)) =
        ForgetEnrichment.homTo H (E φ) ≫ k := by
    obtain ⟨φ, rfl⟩ := (homEnrichedEquiv x y).surjective φ
    have hE : E (homEnrichedEquiv x y φ) = homEnrichedEquiv fx fy (F.map φ) :=
      congrArg (fun a : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
        homEnrichedEquiv fx fy (F.map a)) (Equiv.symm_apply_apply _ φ)
    refine (homTo_comp_eq_postHom _ _).trans ((congrArg (_ ≫ ·)
      (postHom_component η x y)).trans ((Category.assoc _ _ _).symm.trans ?_))
    exact congrArg (· ≫ k) ((homEnrichedEquiv_map f φ).trans
      (congrArg (ForgetEnrichment.homTo H) hE).symm)
  refine ⟨fun φ ψ h ↦ E.injective ?_, fun χ ↦ ?_⟩
  · have h' := congrArg (ForgetEnrichment.homTo H) h
    dsimp only at h'
    rw [key, key] at h'
    exact (cancel_mono k).1 h'
  · refine ⟨E.symm (ForgetEnrichment.homOf H (ForgetEnrichment.homTo H χ ≫ inv k)), ?_⟩
    change ForgetEnrichment.homTo H (_ ≫ eEdge (η.component y)) = ForgetEnrichment.homTo H χ
    rw [key, Equiv.apply_symm_apply, ForgetEnrichment.homTo_homOf, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]

/-- If `hf` is fully faithful, then the components of the unit of an adjunction `f ⊣ g` are
invertible. -/
theorem AdjunctionUnitTransformation.isIso_component (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) [(mapHomotopyCategory f).Full] [(mapHomotopyCategory f).Faithful]
    (x : C _⦋0⦌) : IsIso (ho (η.component x)) := by
  refine (isIso_eEdge_iff _).1 ?_
  obtain ⟨s, hs⟩ := (bijective_comp_component η hη ((f ≫ g).app (op ⦋0⦌) x) x).2 (𝟙 _)
  dsimp only at hs
  refine ⟨s, (bijective_comp_component η hη x x).1 ?_, hs⟩
  dsimp only
  rw [Category.assoc, hs, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A left adjoint functor between ∞-categories is a categorical equivalence if it induces an
equivalence of homotopy categories. -/
theorem IsQuasicategoryLeftAdjoint.categoricalEquivalences_left
    (h : IsQuasicategoryLeftAdjoint f g) [(mapHomotopyCategory f).IsEquivalence] :
    categoricalEquivalences f := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  have hi (x : C _⦋0⦌) : IsIso (eEdge (η.component x)) :=
    (isIso_eEdge_iff _).2 (η.isIso_component hη x)
  have hf : SimplicialMap.IsFullyFaithful f := by
    refine (SimplicialMap.isFullyFaithful_iff Q f).2 fun x y ↦ ?_
    change IsIso (mapHom f x y)
    have := η.isIso_geometricHomMap hη x (f.app (op ⦋0⦌) y)
    have := hi y
    refine (isIso_comp_right_iff _ (η.geometricHomMap x (f.app (op ⦋0⦌) y))).1 ?_
    rw [← postHom_component]
    exact isIso_postHom _ _
  exact (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences f).1
    ((SimplicialMap.isGeometricEquivalence_iff f).2
      ⟨hf, inferInstanceAs (mapHomotopyCategory f).EssSurj⟩)

omit [C.Quasicategory] in
/-- On morphisms of the homotopy category, the comparison map of a transformation `η` applies `hg`
and composes with the component of `η`. -/
private theorem homTo_comp_geometricHomMap (η : AdjunctionUnitTransformation f g) (x : C _⦋0⦌)
    (y : D _⦋0⦌) (φ : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y) :
    ForgetEnrichment.homTo H (homEnrichedEquiv _ _ φ) ≫ η.geometricHomMap x y =
      ForgetEnrichment.homTo H (homEnrichedEquiv x (g.app (op ⦋0⦌) y)
        (ho (η.component x) ≫ (mapHomotopyCategory g).map φ)) := by
  rw [AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc]
  refine (congrArg (· ≫ _) (homEnrichedEquiv_map g φ)).trans ?_
  refine (LeanFormalizations.Quasicategories.EnrichedEquivalence.precomp H
    (eEdge (η.component x)) (homEnrichedEquiv _ _ ((mapHomotopyCategory g).map φ))).trans ?_
  refine congrArg (ForgetEnrichment.homTo H) ?_
  refine (congrArg (· ≫ _) (homEnrichedEquiv_homMk (η.component x)).symm).trans ?_
  exact (homEnrichedEquiv_comp _ _).symm

/-- The component of a unit is universal in the homotopy category. -/
theorem AdjunctionUnitTransformation.bijective_component_comp (η : AdjunctionUnitTransformation f g)
    (hη : η.IsUnit) (x : C _⦋0⦌) (y : D _⦋0⦌) :
    Function.Bijective fun φ : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y ↦
      ho (η.component x) ≫ (mapHomotopyCategory g).map φ := by
  let k := η.geometricHomMap x y
  have : IsIso k := η.isIso_geometricHomMap hη x y
  let e := homEnrichedEquiv (f.app (op ⦋0⦌) x) y
  let d := homEnrichedEquiv x (g.app (op ⦋0⦌) y)
  refine ⟨fun φ ψ h ↦ e.injective ?_, fun χ ↦ ?_⟩
  · have h' := congrArg (fun a ↦ ForgetEnrichment.homTo H (d a)) h
    exact (cancel_mono k).1 ((homTo_comp_geometricHomMap η x y φ).trans
      (h'.trans (homTo_comp_geometricHomMap η x y ψ).symm))
  · refine ⟨e.symm (ForgetEnrichment.homOf H (ForgetEnrichment.homTo H (d χ) ≫ inv k)), ?_⟩
    apply d.injective
    refine (homTo_comp_geometricHomMap η x y _).symm.trans ?_
    change ForgetEnrichment.homTo H (e _) ≫ k = ForgetEnrichment.homTo H (d χ)
    rw [Equiv.apply_symm_apply, ForgetEnrichment.homTo_homOf, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- **Units are detected on homotopy categories.** Suppose that `f` is left adjoint to `g`. A
transformation `η` from the identity to `f ≫ g` is the unit of an adjunction of ∞-categories, in the
sense of HTT Definition 5.2.2.7, if its components are universal in the homotopy category. -/
theorem IsQuasicategoryLeftAdjoint.isUnit_of_bijective_component_comp
    (h : IsQuasicategoryLeftAdjoint f g) (η : AdjunctionUnitTransformation f g)
    (hη : ∀ (x : C _⦋0⦌) (y : D _⦋0⦌), Function.Bijective fun φ :
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y ↦
        ho (η.component x) ≫ (mapHomotopyCategory g).map φ) : η.IsUnit := by
  obtain ⟨ε, hε⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  refine η.isUnit_iff_isIso_geometricHomMap.2 fun x y ↦ ?_
  let fx := f.app (op ⦋0⦌) x
  have hε' := ε.bijective_component_comp hε x
  -- The two components differ by an automorphism `θ` of `f x`.
  obtain ⟨θ, hθ⟩ := (hε' fx).2 (ho (η.component x))
  obtain ⟨θ', hθ'⟩ := (hη x fx).2 (ho (ε.component x))
  dsimp only at hθ hθ'
  have : IsIso θ := by
    refine ⟨θ', (hε' fx).1 ?_, (hη x fx).1 ?_⟩
    · dsimp only
      rw [Functor.map_comp, ← Category.assoc, hθ, hθ']
      exact ((congrArg (_ ≫ ·) ((mapHomotopyCategory g).map_id _)).trans (Category.comp_id _)).symm
    · dsimp only
      rw [Functor.map_comp, ← Category.assoc, hθ', hθ]
      exact ((congrArg (_ ≫ ·) ((mapHomotopyCategory g).map_id _)).trans (Category.comp_id _)).symm
  obtain ⟨e, he⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom θ
  let e : Edge fx fx := e
  have he : ho e = θ := he
  have h₁ : eEdge (η.component x) = eEdge (ε.component x) ≫ eEdge (e.map g) := by
    rw [← homEnrichedEquiv_homMk, ← homEnrichedEquiv_homMk, ← homEnrichedEquiv_homMk, ← hθ, ← he]
    exact homEnrichedEquiv_comp _ _
  have h₂ : preHom (eEdge e) (eVertex D y) ≫ ε.geometricHomMap x y = η.geometricHomMap x y := by
    rw [AdjunctionUnitTransformation.geometricHomMap_eq,
      AdjunctionUnitTransformation.geometricHomMap_eq, ← Category.assoc]
    refine (congrArg (· ≫ _) (preHom_map g e y)).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (_ ≫ ·) ?_
    refine (eHomWhiskerRight_comp H _ _ _).symm.trans ?_
    exact congrArg (fun a ↦ preHom a _) h₁.symm
  have : IsIso (eEdge e) := (isIso_eEdge_iff _).2 (he ▸ inferInstance)
  have := isIso_preHom (eEdge e) (eVertex D y)
  have := ε.isIso_geometricHomMap hε x y
  rw [← h₂]
  infer_instance

end

/-- Two functors into an ∞-category are homotopic if there is a natural transformation between them
whose components are invertible. This is the converse of `AreHomotopic.exists_homotopy`. -/
theorem areHomotopic_of_forall_isIso [C.Quasicategory] {f g : A ⟶ C} (β : SSet.Homotopy f g)
    (hβ : ∀ x : A _⦋0⦌,
      IsIso (ho (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x))) :
    AreHomotopic f g := by
  let a := curry β.h
  have hv (i : Fin 2) (k : A ⟶ C)
      (hk : lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ β.h = k) :
      ((ihom A).obj C).δ i (SSet.yonedaEquiv a) = functionSpaceVertexEquiv A C k := by
    rw [← hk, ← curry_vertex, Equiv.apply_symm_apply, ← stdSimplex.yonedaEquiv_δ_comp]
    fin_cases i
    · rw [show stdSimplex.δ (⟨0, by decide⟩ : Fin 2) = _ from stdSimplex.δ_zero_eq_const]
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · rw [show stdSimplex.δ (⟨1, by decide⟩ : Fin 2) = _ from stdSimplex.δ_one_eq_const]
      rw [SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
  have ha : IsIso (ho (Edge.mk' (SSet.yonedaEquiv a))) :=
    (isEquivalenceEdge_iff_pointwise a).2 fun x ↦ by
      have h : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry a = SSet.yonedaEquiv.symm
          (Edge.ofSimplicialObjectHomotopy β.toSimplicialObjectHomotopy x).edge := by
        rw [simplicialHomotopy_component_yoneda, uncurry_curry]
      rw [h]
      exact isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm (hβ x)
  refine (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 (Quotient.sound ?_)
  exact ⟨eqToIso (congrArg HomotopyCategory.mk (hv 1 f β.h₀).symm) ≪≫
    @asIso _ _ _ _ (ho (Edge.mk' (SSet.yonedaEquiv a))) ha ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hv 0 g β.h₁))⟩

end

end HigherToposTheory
