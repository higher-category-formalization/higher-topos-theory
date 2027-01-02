module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter4.NerveFunctorInvariance
public import HigherToposTheory.Chapter5.EnrichedNerveAdjunction
public import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces

/-!
# Nerves of ordinary adjunctions

An adjunction `F ⊣ G` of ordinary categories gives an adjunction of quasicategories
`N(F) ⊣ N(G)` in the sense of
[HTT Definition 5.2.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358).
The constant simplicial enrichment turns the adjunction into an enriched adjunction
whose hom objects are constant, hence Kan. HTT Corollary 5.2.4.5
(`isQuasicategoryLeftAdjoint_coherentNerve`) gives the adjunction on coherent nerves.
The coherent nerve of the constant enrichment is the ordinary nerve
(`discreteSimplicialNerveIso`), naturally in the functor, so the adjunction transports.
A fully faithful functor has fully faithful nerve, by HTT Remark 1.2.10.2 for the
coherent nerve. We also record that an edge of a nerve is invertible in the homotopy
category exactly when its morphism is an isomorphism.

The categories may have objects and morphisms in different universes. They are first
made small with `AsSmall`, whose nerve is isomorphic to the original nerve.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace HigherToposTheory

noncomputable section

namespace OrdinaryNerveAdjunction

local notation "Disc" => discreteSimplicialCategory

/-- Each hom object of the constant enrichment is the constant simplicial set on the hom set. -/
private def discreteHomConstIso (C : Type u) [SmallCategory C] (x y : Disc (Cat.of C)) :
    (x ⟶[SSet.{u}] y) ≅ (SimplicialObject.const (Type u)).obj ((show C from x) ⟶ (show C from y)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro m n a
    ext f
    exact discreteSimplicialHom_restrict (C := Cat.of C) a f)

/-- Constant hom objects are Kan complexes. -/
private theorem discreteHom_kanComplex (C : Type u) [SmallCategory C] (x y : Disc (Cat.of C)) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  have : HomotopicalAlgebra.Fibration (discreteHomConstIso C x y).hom :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{u}).of_isIso _)
  exact HomotopicalAlgebra.isFibrant_of_fibration (discreteHomConstIso C x y).hom

section Small

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {F : C ⥤ D} {G : D ⥤ C}

/-- The adjunction bijection as an isomorphism of constant hom objects. -/
private def discreteHomIso (adj : F ⊣ G) (c : Disc (Cat.of C)) (d : Disc (Cat.of D)) :
    (c ⟶[SSet.{u}] (discreteSimplicialMap G.toCatHom).obj d) ≅
      ((discreteSimplicialMap F.toCatHom).obj c ⟶[SSet.{u}] d) :=
  NatIso.ofComponents (fun _ ↦ (adj.homEquiv (show C from c) (show D from d)).symm.toIso)
    (by
      intro m n a
      ext f
      exact (congrArg (adj.homEquiv (show C from c) (show D from d)).symm
        (discreteSimplicialHom_restrict (C := Cat.of C) a f)).trans
        (discreteSimplicialHom_restrict (C := Cat.of D) a _).symm)

/-- The constant enrichment of an ordinary adjunction. -/
private def discreteAdjunction (adj : F ⊣ G) :
    SimplicialEnrichedAdjunction (discreteSimplicialMap F.toCatHom)
      (discreteSimplicialMap G.toCatHom) :=
  SimplicialEnrichedAdjunction.ofHomIso (discreteHomIso adj)
    (fun a b d ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact (adj.homEquiv_naturality_left_symm (X := show C from b) (X' := show C from a)
        (Y := show D from d) f g).symm)
    (fun c a b ↦ by
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      exact (adj.homEquiv_naturality_right_symm (X := show C from c) (Y := show D from a)
        (Y' := show D from b) f g).symm)

private theorem isQuasicategoryLeftAdjoint_nerveMap_small (adj : F ⊣ G) :
    IsQuasicategoryLeftAdjoint (nerveMap F) (nerveMap G) :=
  (isQuasicategoryLeftAdjoint_coherentNerve (discreteAdjunction adj)
      (discreteHom_kanComplex C) (discreteHom_kanComplex D)).of_endpointIso
    (discreteSimplicialNerveIso C) (discreteSimplicialNerveIso D)
    (by simpa using (nerveToDiscreteSimplicialNerve_naturality F).symm)
    (by simpa using (nerveToDiscreteSimplicialNerve_naturality G).symm)

/-- Full faithfulness of simplicial maps is closed under composition. -/
private theorem isFullyFaithful_comp {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  unfold SimplicialMap.IsFullyFaithful SimplicialFunctor.IsFullyFaithful at *
  rw [Functor.map_comp]
  intro x y
  have := hf x y
  have := hg ((coherentRealization.map f).obj x) ((coherentRealization.map f).obj y)
  change IsIso (simplicialGeometricWeakEquivalences.Q.map
    ((coherentRealization.map f).map x y ≫ (coherentRealization.map g).map _ _))
  rw [Functor.map_comp]
  infer_instance

/-- An isomorphism of simplicial sets is fully faithful. -/
private theorem isFullyFaithful_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

private theorem isFullyFaithful_nerveMap_small (hG : G.FullyFaithful) :
    SimplicialMap.IsFullyFaithful (nerveMap G) := by
  have hd : SimplicialFunctor.IsFullyFaithful (discreteSimplicialMap G.toCatHom) := fun x y ↦ by
    have : IsIso ((discreteSimplicialMap G.toCatHom).map x y) :=
      (NatTrans.isIso_iff_isIso_app _).2 fun _ ↦ (isIso_iff_bijective _).2
        (hG.map_bijective (show D from x) (show D from y))
    infer_instance
  have := discreteHom_kanComplex C
  have := discreteHom_kanComplex D
  have hN := (SimplicialFunctor.isFullyFaithful_iff_coherentNerve _).1 hd
  have hsq : nerveMap G = (discreteSimplicialNerveIso D).hom ≫
      simplicialNerveFunctor.map (discreteSimplicialMap G.toCatHom) ≫
        (discreteSimplicialNerveIso C).inv := by
    rw [discreteSimplicialNerveIso_hom, ← nerveToDiscreteSimplicialNerve_naturality_assoc,
      ← discreteSimplicialNerveIso_hom, Iso.hom_inv_id, Category.comp_id]
  rw [hsq]
  exact isFullyFaithful_comp (isFullyFaithful_of_isIso _)
    (isFullyFaithful_comp hN (isFullyFaithful_of_isIso _))

end Small

section AsSmall

variable (C : Type u) [Category.{v} C]

/-- Postcomposition with `AsSmall.up` on composable chains. -/
private def toAsSmallNerve : nerve C ⟶ nerve (AsSmall.{max u v} C) where
  app _ := ↾fun x ↦ x ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- Postcomposition with `AsSmall.down` on composable chains. -/
private def fromAsSmallNerve : nerve (AsSmall.{max u v} C) ⟶ nerve C where
  app _ := ↾fun x ↦ x ⋙ AsSmall.down
  naturality _ _ _ := rfl

/-- The nerve of a category is isomorphic to the nerve of its small model. -/
private def asSmallNerveIso : nerve C ≅ nerve (AsSmall.{max u v} C) where
  hom := toAsSmallNerve C
  inv := fromAsSmallNerve C
  hom_inv_id := rfl
  inv_hom_id := rfl

end AsSmall

end OrdinaryNerveAdjunction

open OrdinaryNerveAdjunction

section General

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The nerve of an ordinary adjunction `F ⊣ G` is an adjunction of quasicategories
(HTT Definition 5.2.2.1). The categories `C` and `D` share their object universe `u` and
their hom universe `v`, which may differ from each other. -/
theorem isQuasicategoryLeftAdjoint_nerveMap {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    IsQuasicategoryLeftAdjoint (nerveMap F) (nerveMap G) :=
  (isQuasicategoryLeftAdjoint_nerveMap_small
      ((AsSmall.equiv.symm.toAdjunction.comp adj).comp AsSmall.equiv.toAdjunction)).of_endpointIso
    (asSmallNerveIso C) (asSmallNerveIso D) rfl rfl

/-- The nerve of a fully faithful functor is fully faithful (HTT Definition 1.2.10.1). The
categories `C` and `D` share their object universe `u` and their hom universe `v`, which may
differ from each other. -/
theorem isFullyFaithful_nerveMap {G : D ⥤ C} (hG : G.FullyFaithful) :
    SimplicialMap.IsFullyFaithful (nerveMap G) := by
  have h := isFullyFaithful_nerveMap_small
    (AsSmall.equiv.symm.fullyFaithfulFunctor.comp (hG.comp AsSmall.equiv.fullyFaithfulFunctor))
  have hsq : nerveMap G = (asSmallNerveIso D).hom ≫
      nerveMap (AsSmall.down ⋙ G ⋙ AsSmall.up) ≫ (asSmallNerveIso C).inv := rfl
  rw [hsq]
  exact isFullyFaithful_comp (isFullyFaithful_of_isIso _)
    (isFullyFaithful_comp h (isFullyFaithful_of_isIso _))

/-- The functor from the homotopy category of a nerve to the original category. This is
Mathlib's `SSet.Truncated.HomotopyCategory.descOfTruncation` at the identity, written with
`lift` so that the category need not be small. -/
private def nerveHomotopyCategoryFunctor (C : Type u) [Category.{v} C] :
    (nerve C).HomotopyCategory ⥤ C :=
  SSet.Truncated.HomotopyCategory.lift (fun x ↦ nerveEquiv x)
    (fun e ↦ nerve.homEquiv (SSet.Edge.ofTruncated e))
    (fun x ↦ by simpa using! nerve.homEquiv_id x)
    (fun h ↦ nerve.homEquiv_comp h)

private theorem nerveHomotopyCategoryFunctor_map_homMk {x y : (nerve C) _⦋0⦌}
    (e : (nerve C).Edge x y) :
    (nerveHomotopyCategoryFunctor C).map (SSet.HomotopyCategory.homMk e) = nerve.homEquiv e := by
  unfold nerveHomotopyCategoryFunctor SSet.HomotopyCategory.homMk
  exact Category.id_comp _

/-- An edge of the nerve of a category is invertible in the homotopy category exactly
when its morphism is an isomorphism. -/
theorem isIso_homMk_nerve_iff {x y : (nerve C) _⦋0⦌} (e : (nerve C).Edge x y) :
    IsIso (SSet.HomotopyCategory.homMk e) ↔ IsIso (nerve.homEquiv e) := by
  constructor
  · intro h
    rw [← nerveHomotopyCategoryFunctor_map_homMk]
    exact Functor.map_isIso (nerveHomotopyCategoryFunctor C) (SSet.HomotopyCategory.homMk e)
  · intro h
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
    have : IsIso f := by
      rw [nerve.homEquiv_edgeMk] at h
      exact h
    obtain ⟨h₁⟩ := (nerve.nonempty_compStruct_iff f (inv f) (𝟙 a)).2 (IsIso.hom_inv_id f)
    obtain ⟨h₂⟩ := (nerve.nonempty_compStruct_iff (inv f) f (𝟙 b)).2 (IsIso.inv_hom_id f)
    refine ⟨SSet.HomotopyCategory.homMk (nerve.edgeMk (inv f)), ?_, ?_⟩
    · rw [SSet.HomotopyCategory.homMk_comp_homMk h₁, nerve.edgeMk_id]
      exact SSet.HomotopyCategory.homMk_id _
    · rw [SSet.HomotopyCategory.homMk_comp_homMk h₂, nerve.edgeMk_id]
      exact SSet.HomotopyCategory.homMk_id _

end General

/-- The nerve of an equivalence of small categories is a categorical equivalence. -/
theorem isCategoricalEquivalence_nerve_of_functorEquivalence
    {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    SimplicialMap.IsCategoricalEquivalence (nerveMap F) := by
  refine (SimplicialMap.isGeometricEquivalence_iff _).2
    ⟨isFullyFaithful_nerveMap (.ofFullyFaithful F), ⟨fun Y ↦ ?_⟩⟩
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective Y
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  let a := F.objPreimage b
  let e := nerve.edgeMk (F.objObjPreimageIso b).hom
  have he : IsIso (HomotopyCategory.homMk e) := (isIso_homMk_nerve_iff e).2 (by
    rw [nerve.homEquiv_edgeMk]
    exact ⟨(F.objObjPreimageIso b).inv, (F.objObjPreimageIso b).hom_inv_id,
      (F.objObjPreimageIso b).inv_hom_id⟩)
  exact ⟨HomotopyCategory.mk (nerveEquiv.symm a), ⟨
    eqToIso (congrArg HomotopyCategory.mk (nerveMap_app_mk₀ F a)) ≪≫
      @asIso _ _ _ _ (HomotopyCategory.homMk e) he⟩⟩

end

end HigherToposTheory
