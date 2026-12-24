module

public import HigherToposTheory.Chapter1.DiagramModelMorphismClasses
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter7.CoveringNerveSheafCriterion

import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Simplicial enrichment and tensor–cotensor compatibility for diagrams of simplicial sets

For any small category `J`, the diagram category `J ⥤ SSet.{u}` carries the canonical simplicial
enrichment with mapping spaces `simplicialPresheafMappingSpace P F` (`Map(P, F)_n = Hom(P ⊗ Δ[n], F)`),
pointwise tensor `P ⊗ K`, and pointwise cotensor `F ⋙ ihom K`.

This generalizes the preorder case in `HigherToposTheory.Chapter7.SpacesOverBaseModel` to an
arbitrary small indexing category `J`, and verifies both criteria of HTT Proposition A.3.1.7
(`isSimplicialModelCategory_iff`) for any model structure on `J ⥤ SSet.{u}` whose cofibrations
are the injective cofibrations and whose weak equivalences contain the objectwise weak homotopy
equivalences.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits MonoidalCategory MonoidalClosed
  MorphismProperty HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

section Enrichment

variable (J : Type u) [SmallCategory J]

/-- The simplicial enrichment on `J ⥤ SSet.{u}` with mapping spaces
`simplicialPresheafMappingSpace P F` (`Map(P, F)_n = Hom(P ⊗ Δ[n], F)`). -/
@[expose, instance_reducible]
def diagramSimplicialEnrichment : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) where
  Hom P F := simplicialPresheafMappingSpace P F
  id P :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦
        { app := fun V ↦ CartesianMonoidalCategory.fst (P.obj V) (stdSimplex.obj n.unop)
          naturality := fun _ _ _ ↦ by
            ext m x; rfl }
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _
        apply NatTrans.ext; funext V; ext m x; rfl }
  comp P Q R :=
    { app := fun n ↦ TypeCat.ofHom fun pair ↦
        { app := fun V ↦
            CartesianMonoidalCategory.lift (pair.1.app V)
              (CartesianMonoidalCategory.snd (P.obj V) (stdSimplex.obj n.unop)) ≫ pair.2.app V
          naturality := fun V W w ↦ by
            ext m ⟨x, t⟩
            have h1 : (pair.1.app W).app m ((P.map w).app m x, t) =
                (Q.map w).app m ((pair.1.app V).app m (x, t)) :=
              congrArg (fun φ : P.obj V ⊗ stdSimplex.obj n.unop ⟶ Q.obj W ↦ φ.app m (x, t))
                (pair.1.naturality w)
            have h2 : (pair.2.app W).app m ((Q.map w).app m ((pair.1.app V).app m (x, t)), t) =
                (R.map w).app m ((pair.2.app V).app m ((pair.1.app V).app m (x, t), t)) :=
              congrArg (fun φ : Q.obj V ⊗ stdSimplex.obj n.unop ⟶ R.obj W ↦
                φ.app m ((pair.1.app V).app m (x, t), t)) (pair.2.naturality w)
            exact (congrArg (fun y ↦ (pair.2.app W).app m (y, t)) h1).trans h2 }
      naturality := fun {m n} f ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨α, β⟩
        apply NatTrans.ext; funext V; ext d ⟨x, t⟩
        rfl }
  id_comp P Q := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, α⟩
    apply NatTrans.ext; funext V; ext d ⟨x, t⟩; rfl
  comp_id P Q := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨α, _⟩
    apply NatTrans.ext; funext V; ext d ⟨x, t⟩; rfl
  assoc P Q R S := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨α, β⟩, γ⟩
    apply NatTrans.ext; funext V; ext d ⟨x, t⟩; rfl
  homEquiv {P Q} :=
    { toFun := fun f ↦
        { app := fun n ↦ TypeCat.ofHom fun _ ↦
            { app := fun V ↦
                CartesianMonoidalCategory.fst (P.obj V) (stdSimplex.obj n.unop) ≫ f.app V
              naturality := fun V W w ↦ by
                ext m ⟨x, _⟩
                exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality w) m) x }
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro _
            apply NatTrans.ext; funext V; ext m ⟨x, _⟩; rfl }
      invFun := fun η ↦
        { app := fun V ↦
            { app := fun m ↦ TypeCat.ofHom fun x ↦
                ((η.app (op ⦋0⦌) PUnit.unit).app V).app m
                  (x, stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0))
              naturality := fun {m n} g ↦ by
                apply ConcreteCategory.hom_ext; intro x
                exact congrArg (fun φ : (P.obj V ⊗ Δ[0]).obj m ⟶ (Q.obj V).obj n ↦
                  φ (x, stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)))
                  (((η.app (op ⦋0⦌) PUnit.unit).app V).naturality g) }
          naturality := fun V W w ↦ by
            ext m x
            exact congrArg (fun φ : P.obj V ⊗ Δ[0] ⟶ Q.obj W ↦
              φ.app m (x, stdSimplex.objEquiv.symm (SimplexCategory.const m.unop ⦋0⦌ 0)))
              ((η.app (op ⦋0⦌) PUnit.unit).naturality w) }
      left_inv := fun f ↦ by
        apply NatTrans.ext; funext V; ext m x; rfl
      right_inv := fun η ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
        have hu : u = PUnit.unit := rfl
        subst hu
        apply NatTrans.ext; funext V; ext m ⟨x, t⟩
        have hnat : η.app n PUnit.unit =
            presheafTensorMapRight P (stdSimplex.map (SimplexCategory.const n.unop ⦋0⦌ 0)) ≫
              η.app (op ⦋0⦌) PUnit.unit :=
          congrArg (fun φ : (𝟙_ SSet.{u}).obj (op ⦋0⦌) ⟶
              (simplicialPresheafMappingSpace P Q).obj n ↦
            φ PUnit.unit) (η.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
        have hnat' := congrArg (fun k : presheafTensor P (stdSimplex.obj n.unop) ⟶ Q ↦
          (k.app V).app m (x, t)) hnat
        exact hnat'.symm }
  homEquiv_id P := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
    apply NatTrans.ext; funext V; ext m ⟨x, _⟩; rfl
  homEquiv_comp f g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
    apply NatTrans.ext; funext V; ext m ⟨x, _⟩; rfl

/-- Objectwise tensor bifunctor `(J ⥤ SSet.{u}) ⥤ SSet.{u} ⥤ (J ⥤ SSet.{u})`. -/
abbrev diagramTensorBifunctor :
    (J ⥤ SSet.{u}) ⥤ SSet.{u} ⥤ (J ⥤ SSet.{u}) where
  obj P :=
    { obj := fun K ↦ presheafTensor P K
      map := fun g ↦ presheafTensorMapRight P g
      map_id := fun K ↦ by
        apply NatTrans.ext; funext V; exact MonoidalCategory.whiskerLeft_id (P.obj V) K
      map_comp := fun f g ↦ by
        apply NatTrans.ext; funext V; exact MonoidalCategory.whiskerLeft_comp (P.obj V) f g }
  map f :=
    { app := fun K ↦ presheafTensorMapLeft f K
      naturality := fun _ _ g ↦ by
        apply NatTrans.ext; funext V; exact (whisker_exchange (f.app V) g).symm }
  map_id P := by
    apply NatTrans.ext; funext K; apply NatTrans.ext; funext V
    exact MonoidalCategory.id_whiskerRight (P.obj V) K
  map_comp f g := by
    apply NatTrans.ext; funext K; apply NatTrans.ext; funext V
    exact MonoidalCategory.comp_whiskerRight (f.app V) (g.app V) K

/-- Objectwise cotensor bifunctor `SSet.{u}ᵒᵖ ⥤ (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u})`. -/
abbrev diagramCotensorBifunctor :
    SSet.{u}ᵒᵖ ⥤ (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u}) where
  obj K :=
    { obj := fun F ↦ F ⋙ MonoidalClosed.internalHom.obj K
      map := fun f ↦ CategoryTheory.Functor.whiskerRight f (MonoidalClosed.internalHom.obj K)
      map_id := fun F ↦ by
        apply NatTrans.ext; funext V; exact (MonoidalClosed.internalHom.obj K).map_id (F.obj V)
      map_comp := fun f g ↦ by
        apply NatTrans.ext; funext V
        exact (MonoidalClosed.internalHom.obj K).map_comp (f.app V) (g.app V) }
  map g :=
    { app := fun F ↦ CategoryTheory.Functor.whiskerLeft F (MonoidalClosed.internalHom.map g)
      naturality := fun _ _ f ↦ by
        apply NatTrans.ext; funext V
        exact ((MonoidalClosed.internalHom.map g).naturality (f.app V)).symm }
  map_id K := by
    apply NatTrans.ext; funext F; apply NatTrans.ext; funext V
    exact NatTrans.congr_app (MonoidalClosed.internalHom.map_id K) (F.obj V)
  map_comp f g := by
    apply NatTrans.ext; funext F; apply NatTrans.ext; funext V
    exact NatTrans.congr_app (MonoidalClosed.internalHom.map_comp f g) (F.obj V)

private theorem isIso_curry_of_bijective {K A Z : SSet.{u}} (u : K ⊗ A ⟶ Z)
    (h : ∀ n : SimplexCategory,
      Function.Bijective (fun g : stdSimplex.obj n ⟶ A ↦ (K ◁ g) ≫ u)) :
    IsIso (MonoidalClosed.curry u) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [CategoryTheory.isIso_iff_bijective]
  have hcomp : (fun g : stdSimplex.obj n.unop ⟶ A ↦ (K ◁ g) ≫ u) =
      ((ihom.adjunction K).homEquiv (stdSimplex.obj n.unop) Z).symm ∘
        (SSet.yonedaEquiv.symm ∘ (MonoidalClosed.curry u).app n ∘ SSet.yonedaEquiv) := by
    funext g
    dsimp only [Function.comp_apply]
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    change (K ◁ g) ≫ u = MonoidalClosed.uncurry (g ≫ MonoidalClosed.curry u)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hbij := h n.unop
  rw [hcomp] at hbij
  have hbij2 := (Function.Bijective.of_comp_iff'
    (((ihom.adjunction K).homEquiv (stdSimplex.obj n.unop) Z).symm.bijective) _).mp hbij
  have hbij3 := (Function.Bijective.of_comp_iff' SSet.yonedaEquiv.symm.bijective _).mp hbij2
  exact (Function.Bijective.of_comp_iff _ SSet.yonedaEquiv.bijective).mp hbij3

private def diagramTensorHomAdj (P : J ⥤ SSet.{u}) :
    letI := diagramSimplicialEnrichment J
    (diagramTensorBifunctor J).obj P ⊣ (eHomFunctor SSet.{u} (J ⥤ SSet.{u})).obj (op P) :=
  letI := diagramSimplicialEnrichment J
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K F ↦
        { toFun := fun f ↦
            { app := fun n ↦ TypeCat.ofHom fun a ↦
                presheafTensorMapRight P (SSet.yonedaEquiv.symm a) ≫ f
              naturality := fun {m n} g ↦ by
                apply ConcreteCategory.hom_ext; intro a
                apply NatTrans.ext; funext V; ext d ⟨x, c⟩
                change (f.app V).app d (x, K.map (stdSimplex.objEquiv c).op (K.map g a)) =
                  (f.app V).app d (x, K.map (stdSimplex.objEquiv c ≫ g.unop).op a)
                rw [op_comp, CategoryTheory.Functor.map_comp]
                rfl }
          invFun := fun η ↦
            { app := fun V ↦
                { app := fun n ↦ TypeCat.ofHom fun pair ↦
                    ((η.app n pair.2).app V).app n (pair.1, stdSimplex.objEquiv.symm (𝟙 n.unop))
                  naturality := fun {m n} g ↦ by
                    apply ConcreteCategory.hom_ext; rintro ⟨x, a⟩
                    have h1 : η.app n (K.map g a) =
                        presheafTensorMapRight P (stdSimplex.map g.unop) ≫ η.app m a :=
                      congrArg (fun φ : K.obj m ⟶ (simplicialPresheafMappingSpace P F).obj n ↦
                        φ a) (η.naturality g)
                    have h1' : ((η.app n (K.map g a)).app V).app n
                        ((P.obj V).map g x, stdSimplex.objEquiv.symm (𝟙 n.unop)) =
                        ((η.app m a).app V).app n
                          ((P.obj V).map g x, (stdSimplex.map g.unop).app n
                            (stdSimplex.objEquiv.symm (𝟙 n.unop))) :=
                      congrArg (fun k : presheafTensor P (stdSimplex.obj n.unop) ⟶ F ↦
                        (k.app V).app n ((P.obj V).map g x, stdSimplex.objEquiv.symm (𝟙 n.unop))) h1
                    have h2 : ((η.app m a).app V).app n
                        ((P.obj V).map g x, (stdSimplex.obj m.unop).map g
                          (stdSimplex.objEquiv.symm (𝟙 m.unop))) =
                        (F.obj V).map g (((η.app m a).app V).app m
                          (x, stdSimplex.objEquiv.symm (𝟙 m.unop))) :=
                      congrArg (fun φ : (P.obj V ⊗ stdSimplex.obj m.unop).obj m ⟶ (F.obj V).obj n ↦
                        φ (x, stdSimplex.objEquiv.symm (𝟙 m.unop)))
                        (((η.app m a).app V).naturality g)
                    exact h1'.trans ((congrArg (fun c ↦ ((η.app m a).app V).app n
                      ((P.obj V).map g x, c)) (by
                        apply stdSimplex.objEquiv.injective
                        change 𝟙 n.unop ≫ g.unop = g.unop ≫ 𝟙 m.unop
                        rw [Category.id_comp, Category.comp_id])).trans h2) }
              naturality := fun V W w ↦ by
                ext n ⟨x, a⟩
                exact congrArg (fun φ : P.obj V ⊗ stdSimplex.obj n.unop ⟶ F.obj W ↦
                  φ.app n (x, stdSimplex.objEquiv.symm (𝟙 n.unop))) ((η.app n a).naturality w) }
          left_inv := fun f ↦ by
            apply NatTrans.ext; funext V; ext n ⟨x, a⟩
            change (f.app V).app n (x, K.map (𝟙 n.unop).op a) = (f.app V).app n (x, a)
            rw [op_id, CategoryTheory.Functor.map_id]; rfl
          right_inv := fun η ↦ by
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
            apply NatTrans.ext; funext V; ext d ⟨x, c⟩
            have hnat : η.app d (K.map (stdSimplex.objEquiv c).op a) =
                presheafTensorMapRight P (stdSimplex.map (stdSimplex.objEquiv c)) ≫ η.app n a :=
              congrArg (fun φ : K.obj n ⟶ (simplicialPresheafMappingSpace P F).obj d ↦
                φ a) (η.naturality (stdSimplex.objEquiv c).op)
            have hnat' := congrArg (fun k : presheafTensor P (stdSimplex.obj d.unop) ⟶ F ↦
              (k.app V).app d (x, stdSimplex.objEquiv.symm (𝟙 d.unop))) hnat
            change (((η.app d (K.map (stdSimplex.objEquiv c).op a)).app V).app d
              (x, stdSimplex.objEquiv.symm (𝟙 d.unop))) = ((η.app n a).app V).app d (x, c)
            rw [hnat']
            change ((η.app n a).app V).app d (x,
              (stdSimplex.map (stdSimplex.objEquiv c)).app d
                (stdSimplex.objEquiv.symm (𝟙 d.unop))) = ((η.app n a).app V).app d (x, c)
            congr 1; apply Prod.ext
            · rfl
            · apply stdSimplex.objEquiv.injective
              change 𝟙 d.unop ≫ stdSimplex.objEquiv c = stdSimplex.objEquiv c
              exact Category.id_comp _ }
      homEquiv_naturality_left_symm := fun g η ↦ by
        apply NatTrans.ext; funext V; ext n ⟨x, a⟩; rfl
      homEquiv_naturality_right := fun f g ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
        apply NatTrans.ext; funext V; ext d ⟨x, c⟩; rfl }

private def diagramTensorHom :
    letI := diagramSimplicialEnrichment J
    diagramTensorBifunctor J ⊣₂ eHomFunctor SSet.{u} (J ⥤ SSet.{u}) :=
  letI := diagramSimplicialEnrichment J
  ParametrizedAdjunction.mk' (diagramTensorHomAdj J) fun {_ _} f {_ _} g ↦ by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
    apply NatTrans.ext; funext V; ext d ⟨x, c⟩; rfl

private def diagramTensorCotensorAdj (K : SSet.{u}) :
    (diagramTensorBifunctor J).flip.obj K ⊣ (diagramCotensorBifunctor J).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P F ↦
        { toFun := fun f ↦
            { app := fun V ↦
                MonoidalClosed.curry ((β_ K (P.obj V)).hom ≫ (f.app V : P.obj V ⊗ K ⟶ F.obj V))
              naturality := fun V W w ↦ by
                apply MonoidalClosed.uncurry_injective
                let fV : P.obj V ⊗ K ⟶ F.obj V := f.app V
                let fW : P.obj W ⊗ K ⟶ F.obj W := f.app W
                calc MonoidalClosed.uncurry (P.map w ≫ MonoidalClosed.curry ((β_ K (P.obj W)).hom ≫ fW))
                  _ = K ◁ P.map w ≫ (β_ K (P.obj W)).hom ≫ fW := by
                      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
                  _ = (β_ K (P.obj V)).hom ≫ P.map w ▷ K ≫ fW := by
                      rw [← BraidedCategory.braiding_naturality_right_assoc]
                  _ = (β_ K (P.obj V)).hom ≫ fV ≫ F.map w := by
                      rw [show P.map w ▷ K ≫ fW = fV ≫ F.map w from f.naturality w]
                  _ = MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K (P.obj V)).hom ≫ fV) ≫
                        (ihom K).map (F.map w)) := by
                      rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
                        Category.assoc] }
          invFun := fun g ↦
            { app := fun V ↦ (β_ (P.obj V) K).hom ≫
                MonoidalClosed.uncurry (g.app V : P.obj V ⟶ (ihom K).obj (F.obj V))
              naturality := fun V W w ↦ by
                let gV : P.obj V ⟶ (ihom K).obj (F.obj V) := g.app V
                let gW : P.obj W ⟶ (ihom K).obj (F.obj W) := g.app W
                calc P.map w ▷ K ≫ (β_ (P.obj W) K).hom ≫ MonoidalClosed.uncurry gW
                  _ = (β_ (P.obj V) K).hom ≫ K ◁ P.map w ≫ MonoidalClosed.uncurry gW := by
                      rw [BraidedCategory.braiding_naturality_left_assoc]
                  _ = (β_ (P.obj V) K).hom ≫ MonoidalClosed.uncurry (P.map w ≫ gW) := by
                      rw [← MonoidalClosed.uncurry_natural_left]
                  _ = (β_ (P.obj V) K).hom ≫ MonoidalClosed.uncurry (gV ≫ (ihom K).map (F.map w)) := by
                      rw [show P.map w ≫ gW = gV ≫ (ihom K).map (F.map w) from g.naturality w]
                  _ = (β_ (P.obj V) K).hom ≫ MonoidalClosed.uncurry gV ≫ F.map w := by
                      rw [MonoidalClosed.uncurry_natural_right] }
          left_inv := fun f ↦ by
            apply NatTrans.ext; funext V
            let fV : P.obj V ⊗ K ⟶ F.obj V := f.app V
            change (β_ (P.obj V) K).hom ≫
              MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K (P.obj V)).hom ≫ fV)) = fV
            rw [MonoidalClosed.uncurry_curry]
            simp
          right_inv := fun g ↦ by
            apply NatTrans.ext; funext V
            apply MonoidalClosed.uncurry_injective
            let gV : P.obj V ⟶ (ihom K).obj (F.obj V) := g.app V
            change MonoidalClosed.uncurry (MonoidalClosed.curry
              ((β_ K (P.obj V)).hom ≫ (β_ (P.obj V) K).hom ≫ MonoidalClosed.uncurry gV)) =
              MonoidalClosed.uncurry gV
            rw [MonoidalClosed.uncurry_curry]
            simp }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply NatTrans.ext; funext V
        let gV : _ ⟶ (ihom K).obj _ := g.app V
        change (β_ _ K).hom ≫ MonoidalClosed.uncurry (f.app V ≫ gV) =
          f.app V ▷ K ≫ (β_ _ K).hom ≫ MonoidalClosed.uncurry gV
        rw [BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.uncurry_natural_left]
      homEquiv_naturality_right := fun f g ↦ by
        apply NatTrans.ext; funext V
        apply MonoidalClosed.uncurry_injective
        let fV : _ ⊗ K ⟶ _ := f.app V
        calc MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K _).hom ≫ fV ≫ g.app V))
          _ = (β_ K _).hom ≫ fV ≫ g.app V := MonoidalClosed.uncurry_curry _
          _ = ((β_ K _).hom ≫ fV) ≫ g.app V := (Category.assoc _ _ _).symm
          _ = MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K _).hom ≫ fV) ≫
                (ihom K).map (g.app V)) := by
              rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry] }

private def diagramTensorCotensor :
    (diagramTensorBifunctor J).flip ⊣₂ diagramCotensorBifunctor J :=
  ParametrizedAdjunction.mk' (diagramTensorCotensorAdj J) fun {K₁ K₂} f {P F} g ↦ by
    apply NatTrans.ext; funext V
    apply MonoidalClosed.uncurry_injective
    let gV : P.obj V ⊗ K₂ ⟶ F.obj V := g.app V
    calc MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K₁ (P.obj V)).hom ≫ (P.obj V ◁ f) ≫ gV))
      _ = (β_ K₁ (P.obj V)).hom ≫ (P.obj V ◁ f) ≫ gV := MonoidalClosed.uncurry_curry _
      _ = (f ▷ P.obj V) ≫ (β_ K₂ (P.obj V)).hom ≫ gV := by
          rw [← BraidedCategory.braiding_naturality_left_assoc]
      _ = (f ▷ P.obj V) ≫ MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K₂ (P.obj V)).hom ≫ gV)) := by
          rw [MonoidalClosed.uncurry_curry]
      _ = MonoidalClosed.uncurry (MonoidalClosed.curry ((β_ K₂ (P.obj V)).hom ≫ gV) ≫
            (MonoidalClosed.pre f).app (F.obj V)) := by
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
            whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]

private theorem diagram_isIso_tensor (P Q : J ⥤ SSet.{u}) (K : SSet.{u}) :
    letI := diagramSimplicialEnrichment J
    IsIso (MonoidalClosed.curry
      ((((diagramTensorHom J).adj P).unit.app K ⊗ₘ
          𝟙 (simplicialPresheafMappingSpace (presheafTensor P K) Q)) ≫
        eComp SSet.{u} P (presheafTensor P K) Q)) := by
  let _ := diagramSimplicialEnrichment J
  apply isIso_curry_of_bijective
  intro n
  let th := diagramTensorHom J
  let Φ : (stdSimplex.obj n ⟶ simplicialPresheafMappingSpace (presheafTensor P K) Q) ≃
      (K ⊗ stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P Q) :=
    { toFun := fun g ↦
        (K ◁ g) ≫
          (((th.adj P).unit.app K ⊗ₘ 𝟙 (simplicialPresheafMappingSpace (presheafTensor P K) Q)) ≫
            eComp SSet.{u} P (presheafTensor P K) Q)
      invFun := fun h ↦
        SSet.yonedaEquiv.symm
          { app := fun V ↦
              (α_ (P.obj V) K (stdSimplex.obj n)).hom ≫ ((th.homEquiv.symm h).app V)
            naturality := fun V W w ↦ by
              have hnat := (th.homEquiv.symm h).naturality w
              ext d ⟨⟨x, a⟩, c⟩
              exact congrArg (fun φ : P.obj V ⊗ (K ⊗ stdSimplex.obj n) ⟶ Q.obj W ↦
                φ.app d (x, (a, c))) hnat }
      left_inv := fun g ↦ by
        apply SSet.yonedaEquiv.injective
        refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
        apply NatTrans.ext; funext V; ext d ⟨⟨x, a⟩, c⟩
        have hgnat : g.app d c =
            presheafTensorMapRight (presheafTensor P K) (stdSimplex.map (stdSimplex.objEquiv c)) ≫
              SSet.yonedaEquiv g := by
          have := congrArg (fun φ : (stdSimplex.obj n).obj (op n) ⟶
              (simplicialPresheafMappingSpace (presheafTensor P K) Q).obj d ↦
              φ (stdSimplex.objEquiv.symm (𝟙 n)))
            (g.naturality (stdSimplex.objEquiv c).op)
          have hc : (stdSimplex.obj n).map (stdSimplex.objEquiv c).op
              (stdSimplex.objEquiv.symm (𝟙 n)) = c := by
            apply stdSimplex.objEquiv.injective
            change stdSimplex.objEquiv c ≫ 𝟙 n = stdSimplex.objEquiv c
            exact Category.comp_id _
          change g.app d ((stdSimplex.obj n).map (stdSimplex.objEquiv c).op
            (stdSimplex.objEquiv.symm (𝟙 n))) = _ at this
          rw [hc] at this
          exact this
        change ((g.app d c).app V).app d
          ((x, K.map (𝟙 d.unop).op a), stdSimplex.objEquiv.symm (𝟙 d.unop)) =
          ((SSet.yonedaEquiv g).app V).app d ((x, a), c)
        rw [hgnat]
        change ((SSet.yonedaEquiv g).app V).app d
          ((x, K.map (𝟙 d.unop).op a),
            (stdSimplex.map (stdSimplex.objEquiv c)).app d
              (stdSimplex.objEquiv.symm (𝟙 d.unop))) =
          ((SSet.yonedaEquiv g).app V).app d ((x, a), c)
        congr 1; apply Prod.ext
        · apply Prod.ext
          · rfl
          · rw [op_id, CategoryTheory.Functor.map_id]; rfl
        · apply stdSimplex.objEquiv.injective
          change 𝟙 d.unop ≫ stdSimplex.objEquiv c = stdSimplex.objEquiv c
          exact Category.id_comp _
      right_inv := fun h ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, c⟩
        apply NatTrans.ext; funext V; ext m ⟨x, r⟩
        have hnat : h.app m (K.map (stdSimplex.objEquiv r).op a,
            (stdSimplex.obj n).map (stdSimplex.objEquiv r).op c) =
            presheafTensorMapRight P (stdSimplex.map (stdSimplex.objEquiv r)) ≫
              h.app d (a, c) :=
          congrArg (fun φ : (K ⊗ stdSimplex.obj n).obj d ⟶
              (simplicialPresheafMappingSpace P Q).obj m ↦ φ (a, c))
            (h.naturality (stdSimplex.objEquiv r).op)
        have hnat' := congrArg (fun k : presheafTensor P (stdSimplex.obj m.unop) ⟶ Q ↦
          (k.app V).app m (x, stdSimplex.objEquiv.symm (𝟙 m.unop))) hnat
        change ((h.app m (K.map (stdSimplex.objEquiv r).op a,
          (stdSimplex.obj n).map (stdSimplex.objEquiv r).op c)).app V).app m
          (x, stdSimplex.objEquiv.symm (𝟙 m.unop)) = ((h.app d (a, c)).app V).app m (x, r)
        rw [hnat']
        change ((h.app d (a, c)).app V).app m (x,
          (stdSimplex.map (stdSimplex.objEquiv r)).app m
            (stdSimplex.objEquiv.symm (𝟙 m.unop))) = ((h.app d (a, c)).app V).app m (x, r)
        congr 1; apply Prod.ext
        · rfl
        · apply stdSimplex.objEquiv.injective
          change 𝟙 m.unop ≫ stdSimplex.objEquiv r = stdSimplex.objEquiv r
          exact Category.id_comp _ }
  exact Φ.bijective

private theorem diagram_cotensor_eval (P Q : J ⥤ SSet.{u}) (K : SSet.{u}) {n : SimplexCategory}
    (g : stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P
      (((diagramCotensorBifunctor J).obj (op K)).obj Q))
    (d : SimplexCategoryᵒᵖ) (a : K.obj d) (c : (stdSimplex.obj n).obj d) (V : J)
    (m : SimplexCategoryᵒᵖ) (x : (P.obj V).obj m) (r : (stdSimplex.obj d.unop).obj m) :
    letI := diagramSimplicialEnrichment J
    let th := diagramTensorHom J
    let tc := diagramTensorCotensor J
    let Φg : K ⊗ stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P Q :=
      (K ◁ g) ≫ (β_ K _).hom ≫ (_ ◁ th.homEquiv ((tc.adj K).counit.app Q)) ≫
        eComp SSet.{u} P (((diagramCotensorBifunctor J).obj (op K)).obj Q) Q
    ((Φg.app d (a, c)).app V).app m (x, r) =
      (MonoidalClosed.uncurry ((g.app d c).app V)).app m
        (K.map (stdSimplex.objEquiv r).op a, (x, r)) := by
  let _ := diagramSimplicialEnrichment J
  have h : (K ◁ ((g.app d c).app V)) ≫ (ihom.ev K).app (Q.obj V) =
      MonoidalClosed.uncurry ((g.app d c).app V) :=
    (MonoidalClosed.uncurry_eq _).symm
  exact congrArg (fun ψ : K ⊗ (P.obj V ⊗ stdSimplex.obj d.unop) ⟶ Q.obj V ↦
    ψ.app m (K.map (stdSimplex.objEquiv r).op a, (x, r))) h

private theorem diagram_isIso_cotensor (P Q : J ⥤ SSet.{u}) (K : SSet.{u}) :
    letI := diagramSimplicialEnrichment J
    IsIso (MonoidalClosed.curry
      ((β_ K (simplicialPresheafMappingSpace P
          (((diagramCotensorBifunctor J).obj (op K)).obj Q))).hom ≫
        (simplicialPresheafMappingSpace P
          (((diagramCotensorBifunctor J).obj (op K)).obj Q)) ◁
          (diagramTensorHom J).homEquiv (((diagramTensorCotensor J).adj K).counit.app Q) ≫
        eComp SSet.{u} P (((diagramCotensorBifunctor J).obj (op K)).obj Q) Q)) := by
  let _ := diagramSimplicialEnrichment J
  apply isIso_curry_of_bijective
  intro n
  let th := diagramTensorHom J
  let tc := diagramTensorCotensor J
  let inv : (K ⊗ stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P Q) →
      (stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P
        (((diagramCotensorBifunctor J).obj (op K)).obj Q)) := fun h ↦
    SSet.yonedaEquiv.symm
      { app := fun V ↦
          MonoidalClosed.curry
            ((α_ K (P.obj V) (stdSimplex.obj n)).inv ≫
              (β_ K (P.obj V)).hom ▷ stdSimplex.obj n ≫
              (α_ (P.obj V) K (stdSimplex.obj n)).hom ≫
              (th.homEquiv.symm h).app V)
        naturality := fun V W w ↦ by
          apply MonoidalClosed.uncurry_injective
          let ψV : K ⊗ (P.obj V ⊗ stdSimplex.obj n) ⟶ Q.obj V :=
            (α_ K (P.obj V) (stdSimplex.obj n)).inv ≫
              (β_ K (P.obj V)).hom ▷ stdSimplex.obj n ≫
              (α_ (P.obj V) K (stdSimplex.obj n)).hom ≫
              (th.homEquiv.symm h).app V
          let ψW : K ⊗ (P.obj W ⊗ stdSimplex.obj n) ⟶ Q.obj W :=
            (α_ K (P.obj W) (stdSimplex.obj n)).inv ≫
              (β_ K (P.obj W)).hom ▷ stdSimplex.obj n ≫
              (α_ (P.obj W) K (stdSimplex.obj n)).hom ≫
              (th.homEquiv.symm h).app W
          calc MonoidalClosed.uncurry ((P.map w ▷ stdSimplex.obj n) ≫ MonoidalClosed.curry ψW)
            _ = K ◁ (P.map w ▷ stdSimplex.obj n) ≫ ψW := by
                rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
            _ = ψV ≫ Q.map w := by
                have hnat := (th.homEquiv.symm h).naturality w
                ext d ⟨a, ⟨x, c⟩⟩
                exact congrArg (fun φ : P.obj V ⊗ (K ⊗ stdSimplex.obj n) ⟶ Q.obj W ↦
                  φ.app d (x, (a, c))) hnat
            _ = MonoidalClosed.uncurry (MonoidalClosed.curry ψV ≫ (ihom K).map (Q.map w)) := by
                rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry] }
  let Φ : (stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P
        (((diagramCotensorBifunctor J).obj (op K)).obj Q)) ≃
      (K ⊗ stdSimplex.obj n ⟶ simplicialPresheafMappingSpace P Q) :=
    { toFun := fun g ↦
        (K ◁ g) ≫
          ((β_ K _).hom ≫
            (_ ◁ th.homEquiv ((tc.adj K).counit.app Q)) ≫
            eComp SSet.{u} P (((diagramCotensorBifunctor J).obj (op K)).obj Q) Q)
      invFun := inv
      left_inv := fun g ↦ by
        apply SSet.yonedaEquiv.injective
        refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
        apply NatTrans.ext; funext V
        apply MonoidalClosed.uncurry_injective
        refine (MonoidalClosed.uncurry_curry _).trans ?_
        ext d ⟨a, ⟨x, c⟩⟩
        have heval := diagram_cotensor_eval J P Q K g d a c V d x
          (stdSimplex.objEquiv.symm (𝟙 d.unop))
        refine heval.trans ?_
        have hgnat : g.app d c =
            presheafTensorMapRight P (stdSimplex.map (stdSimplex.objEquiv c)) ≫
              SSet.yonedaEquiv g := by
          have := congrArg (fun φ : (stdSimplex.obj n).obj (op n) ⟶
              (simplicialPresheafMappingSpace P _).obj d ↦
              φ (stdSimplex.objEquiv.symm (𝟙 n)))
            (g.naturality (stdSimplex.objEquiv c).op)
          have hc : (stdSimplex.obj n).map (stdSimplex.objEquiv c).op
              (stdSimplex.objEquiv.symm (𝟙 n)) = c := by
            apply stdSimplex.objEquiv.injective
            change stdSimplex.objEquiv c ≫ 𝟙 n = stdSimplex.objEquiv c
            exact Category.comp_id _
          change g.app d ((stdSimplex.obj n).map (stdSimplex.objEquiv c).op
            (stdSimplex.objEquiv.symm (𝟙 n))) = _ at this
          rw [hc] at this
          exact this
        have hu := congrArg (fun ψ : K ⊗ (P.obj V ⊗ stdSimplex.obj d.unop) ⟶ Q.obj V ↦
          ψ.app d (K.map (𝟙 d.unop).op a, (x, stdSimplex.objEquiv.symm (𝟙 d.unop))))
          (show MonoidalClosed.uncurry ((g.app d c).app V) =
              K ◁ (P.obj V ◁ stdSimplex.map (stdSimplex.objEquiv c)) ≫
                MonoidalClosed.uncurry ((SSet.yonedaEquiv g).app V) by
            rw [hgnat]; exact MonoidalClosed.uncurry_natural_left _ _)
        refine hu.trans ?_
        change (MonoidalClosed.uncurry ((SSet.yonedaEquiv g).app V)).app d
          (K.map (𝟙 d.unop).op a,
            (x, (stdSimplex.map (stdSimplex.objEquiv c)).app d
              (stdSimplex.objEquiv.symm (𝟙 d.unop)))) =
          (MonoidalClosed.uncurry ((SSet.yonedaEquiv g).app V)).app d (a, (x, c))
        congr 1; apply Prod.ext
        · rw [op_id, CategoryTheory.Functor.map_id]; rfl
        · apply Prod.ext
          · rfl
          · apply stdSimplex.objEquiv.injective
            change 𝟙 d.unop ≫ stdSimplex.objEquiv c = stdSimplex.objEquiv c
            exact Category.id_comp _
      right_inv := fun h ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, c⟩
        apply NatTrans.ext; funext V; ext m ⟨x, r⟩
        have heval := diagram_cotensor_eval J P Q K (inv h) d a c V m x r
        refine heval.trans ?_
        let ψ : K ⊗ (P.obj V ⊗ stdSimplex.obj n) ⟶ Q.obj V :=
          (α_ K (P.obj V) (stdSimplex.obj n)).inv ≫
            (β_ K (P.obj V)).hom ▷ stdSimplex.obj n ≫
            (α_ (P.obj V) K (stdSimplex.obj n)).hom ≫
            (th.homEquiv.symm h).app V
        have hg_app : ((inv h).app d c).app V =
            (P.obj V ◁ stdSimplex.map (stdSimplex.objEquiv c)) ≫ MonoidalClosed.curry ψ := by
          have hsym : (inv h).app d c =
              presheafTensorMapRight P (stdSimplex.map (stdSimplex.objEquiv c)) ≫
                SSet.yonedaEquiv (inv h) := by
            have := congrArg (fun φ : (stdSimplex.obj n).obj (op n) ⟶
                (simplicialPresheafMappingSpace P _).obj d ↦
                φ (stdSimplex.objEquiv.symm (𝟙 n)))
              ((inv h).naturality (stdSimplex.objEquiv c).op)
            have hc : (stdSimplex.obj n).map (stdSimplex.objEquiv c).op
                (stdSimplex.objEquiv.symm (𝟙 n)) = c := by
              apply stdSimplex.objEquiv.injective
              change stdSimplex.objEquiv c ≫ 𝟙 n = stdSimplex.objEquiv c
              exact Category.comp_id _
            change (inv h).app d ((stdSimplex.obj n).map (stdSimplex.objEquiv c).op
              (stdSimplex.objEquiv.symm (𝟙 n))) = _ at this
            rw [hc] at this
            exact this
          have hy : (SSet.yonedaEquiv (inv h)).app V = MonoidalClosed.curry ψ := by
            have h1 : SSet.yonedaEquiv (inv h) = _ := Equiv.apply_symm_apply SSet.yonedaEquiv _
            exact congrArg (fun φ : presheafTensor P (stdSimplex.obj n) ⟶ _ ↦ φ.app V) h1
          rw [hsym]
          exact congrArg (fun u ↦ (P.obj V ◁ stdSimplex.map (stdSimplex.objEquiv c)) ≫ u) hy
        have hu : MonoidalClosed.uncurry
            (((inv h).app d c).app V : P.obj V ⊗ stdSimplex.obj d.unop ⟶ (ihom K).obj (Q.obj V)) =
            K ◁ (P.obj V ◁ stdSimplex.map (stdSimplex.objEquiv c)) ≫ ψ :=
          (congrArg (fun f : P.obj V ⊗ stdSimplex.obj d.unop ⟶ (ihom K).obj (Q.obj V) ↦
              MonoidalClosed.uncurry f) hg_app).trans
            ((MonoidalClosed.uncurry_natural_left _ _).trans (by rw [MonoidalClosed.uncurry_curry]))
        have hu' := congrArg (fun φ : K ⊗ (P.obj V ⊗ stdSimplex.obj d.unop) ⟶ Q.obj V ↦
          φ.app m (K.map (stdSimplex.objEquiv r).op a, (x, r))) hu
        refine hu'.trans ?_
        have hc : (stdSimplex.map (stdSimplex.objEquiv c)).app m r =
            (stdSimplex.obj n).map (stdSimplex.objEquiv r).op c := by
          apply stdSimplex.objEquiv.injective; rfl
        have hnat : h.app m (K.map (stdSimplex.objEquiv r).op a,
            (stdSimplex.obj n).map (stdSimplex.objEquiv r).op c) =
            presheafTensorMapRight P (stdSimplex.map (stdSimplex.objEquiv r)) ≫
              h.app d (a, c) :=
          congrArg (fun φ : (K ⊗ stdSimplex.obj n).obj d ⟶
              (simplicialPresheafMappingSpace P Q).obj m ↦ φ (a, c))
            (h.naturality (stdSimplex.objEquiv r).op)
        have hnat' := congrArg (fun k : presheafTensor P (stdSimplex.obj m.unop) ⟶ Q ↦
          (k.app V).app m (x, stdSimplex.objEquiv.symm (𝟙 m.unop))) hnat
        change ((h.app m (K.map (stdSimplex.objEquiv r).op a,
          (stdSimplex.map (stdSimplex.objEquiv c)).app m r)).app V).app m
          (x, stdSimplex.objEquiv.symm (𝟙 m.unop)) = ((h.app d (a, c)).app V).app m (x, r)
        rw [hc, hnat']
        change ((h.app d (a, c)).app V).app m (x,
          (stdSimplex.map (stdSimplex.objEquiv r)).app m
            (stdSimplex.objEquiv.symm (𝟙 m.unop))) = ((h.app d (a, c)).app V).app m (x, r)
        congr 1; apply Prod.ext
        · rfl
        · apply stdSimplex.objEquiv.injective
          change 𝟙 m.unop ≫ stdSimplex.objEquiv r = stdSimplex.objEquiv r
          exact Category.id_comp _ }
  exact Φ.bijective

/-- Explicit `SimplicialTensorCotensor` structure on `J ⥤ SSet.{u}` for any small category `J`. -/
def diagramSimplicialTensorCotensor :
    letI := diagramSimplicialEnrichment J
    SimplicialTensorCotensor (C := J ⥤ SSet.{u}) :=
  letI := diagramSimplicialEnrichment J
  { tensor := diagramTensorBifunctor J
    cotensor := diagramCotensorBifunctor J
    tensorHom := diagramTensorHom J
    tensorCotensor := diagramTensorCotensor J
    isIso_tensor := diagram_isIso_tensor J
    isIso_cotensor := diagram_isIso_cotensor J }

/-- For any model structure on `J ⥤ SSet.{u}` whose cofibrations are the injective cofibrations
(pointwise monomorphisms in `SSet.{u}`), the pushout-product of a cofibration with a simplicial
monomorphism is a cofibration. -/
theorem pushoutProductCofibration_of_injectiveCofibrations
    [M : ModelCategory (J ⥤ SSet.{u})]
    (hcof : @cofibrations _ _ M.categoryWithCofibrations =
      @injectiveCofibrations J _ SSet.{u} _ kanQuillenModelCategory.{u}) :
    letI := diagramSimplicialEnrichment J
    (diagramSimplicialTensorCotensor J).PushoutProductCofibration := by
  let : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) := diagramSimplicialEnrichment J
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  intro A B K L i j hi hj
  rw [cofibration_iff, hcof, injectiveCofibrations_iff]
  intro x
  have hix : Cofibration (i.app x) := by
    have hi' : injectiveCofibrations J SSet.{u} i := hcof ▸ (cofibration_iff i).1 hi
    exact (injectiveCofibrations_iff i).1 hi' x
  let P := PushoutObjObj.ofHasPushout (diagramTensorBifunctor J) i j
  let ev := (evaluation J SSet.{u}).obj x
  let Px : (curriedTensor SSet.{u}).PushoutObjObj (i.app x) j :=
    { pt := ev.obj P.pt
      inl := ev.map P.inl
      inr := ev.map P.inr
      isPushout := P.isPushout.map ev
      ι := ev.map P.ι
      inl_ι := (ev.map_comp P.inl P.ι).symm.trans (congrArg ev.map P.inl_ι)
      inr_ι := (ev.map_comp P.inr P.ι).symm.trans (congrArg ev.map P.inr_ι) }
  have hmon : Cofibration j := (cofibration_iff j).2 hj
  exact (kanQuillen_cartesian_pushoutProduct Px hix hmon).1

/-- Every standard-simplex projection `F ⊗ Δ[n] ⟶ F ⊗ Δ[0]` is a pointwise geometric weak
equivalence of simplicial sets. -/
theorem diagramWeakEquivalences_simplexProjection (F : J ⥤ SSet.{u}) (n : ℕ) :
    letI := diagramSimplicialEnrichment J
    letI : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
    diagramWeakEquivalences J SSet.{u}
      ((diagramSimplicialTensorCotensor J).simplexProjection F n) := by
  let : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) := diagramSimplicialEnrichment J
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  rw [diagramWeakEquivalences_iff]
  intro x
  change WeakEquivalence (F.obj x ◁ stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}))
  let s : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const _ _ 0)
  let p : (Δ[n] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  have hsp : s ≫ p = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hs_mono : Mono s := mono_of_mono_fac hsp
  have hs_anodyne : anodyneExtensions s :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences s).2
      ⟨hs_mono, simplicialGeometricWeakEquivalences_stdSimplex s⟩
  have hFs : WeakEquivalence (F.obj x ◁ s) :=
    (weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (anodyneExtensions.whiskerLeft hs_anodyne (F.obj x))).2
  exact weakEquivalence_of_precomp_of_fac (f := F.obj x ◁ s) (g := F.obj x ◁ p) (fg := 𝟙 _)
    (by rw [← MonoidalCategory.whiskerLeft_comp, hsp, MonoidalCategory.whiskerLeft_id])

/-- Every object of `J ⥤ SSet.{u}` is cofibrant whenever the cofibrations are the injective
cofibrations. -/
theorem isCofibrant_of_injectiveCofibrations [M : ModelCategory (J ⥤ SSet.{u})]
    (hcof : @cofibrations _ _ M.categoryWithCofibrations =
      @injectiveCofibrations J _ SSet.{u} _ kanQuillenModelCategory.{u}) (F : J ⥤ SSet.{u}) :
    IsCofibrant F := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  refine ⟨?_⟩
  rw [hcof, injectiveCofibrations_iff]
  intro x
  rw [cofibration_iff]
  change Mono ((initial.to F).app x)
  have hinit : IsInitial ((⊥_ (J ⥤ SSet.{u})).obj x) :=
    initialIsInitial.isInitialObj ((evaluation J SSet.{u}).obj x) _
  let e := hinit.uniqueUpToIso (initialIsInitial (C := SSet.{u}))
  have he : (initial.to F).app x = e.hom ≫ initial.to (F.obj x) := hinit.hom_ext _ _
  rw [he]
  infer_instance

end Enrichment

end

end HigherToposTheory.LocalModelStructure
