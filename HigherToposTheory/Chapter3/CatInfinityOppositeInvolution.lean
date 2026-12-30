module

public import HigherToposTheory.Chapter3.CatInfinityOpposite
import all HigherToposTheory.Chapter3.CatInfinityOpposite
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse

/-!
# The functor `C ↦ Cᵒᵖ` on `Cat_∞` is an involution

`catInfinityOpposite_comp_catInfinityOpposite`: the functor `catInfinityOpposite`, composed with
itself, is homotopic to the identity of `Cat_∞`.

## Method

`catInfinityOpposite` corresponds to the simplicial functor `singularOpposite` on the simplicial
category with the mapping spaces `Sing |K(C, D)|`. This functor uses the homeomorphism
`|X| ≅ |Xᵒᵖ|`, which is an involution (`realizationOpIso_comp`), and the isomorphism
`Fun(C, D)ᵒᵖ ≅ Fun(Cᵒᵖ, Dᵒᵖ)`. As `(Cᵒᵖ)ᵒᵖ = C`, applying it twice is the identity on the image of
`Cat_∞`, as an equality of simplicial functors (`catInfinityUnit_singularOpposite_twice`).
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev G := cgGeometricRealization.{u}
private abbrev Q := cgSingular.{u}
private abbrev I := opFunctorCompOpFunctorIso.{u}

private theorem singularOpIso_comp (X : TopCat.{u}) :
    singularOpIso.hom.app X ≫ opFunctor.map (singularOpIso.hom.app X) =
      I.inv.app (TopCat.toSSet.obj X) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  apply opObjEquiv.injective
  apply opObjEquiv.injective
  apply ULift.ext
  change simplexRev _ ≫ simplexRev _ ≫ x.down = x.down
  rw [← Category.assoc, simplexRev_simplexRev, Category.id_comp]

private theorem cgSingularOpIso_comp (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    cgSingularOpIso.hom.app Y ≫ opFunctor.map (cgSingularOpIso.hom.app Y) =
      I.inv.app (cgSingular.obj Y) := by
  have h : cgSingularOpIso.hom.app Y = cgSingularIso.hom.app Y ≫
      singularOpIso.hom.app (cgForgetToTop.obj Y) ≫ opFunctor.map (cgSingularIso.inv.app Y) := by
    simp [cgSingularOpIso]
  rw [h]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc opFunctor (cgSingularIso.inv.app Y), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have := singularOpIso_comp (cgForgetToTop.obj Y)
  rw [reassoc_of% this]
  have h₁ := I.inv.naturality (cgSingularIso.inv.app Y)
  change _ ≫ _ = _ ≫ opFunctor.map (opFunctor.map _) at h₁
  exact (congrArg (cgSingularIso.hom.app Y ≫ ·) h₁.symm).trans
    (Iso.hom_inv_id_app_assoc cgSingularIso Y _)

private theorem cgSingularOpIso_inv_comp (Y : CompactlyGeneratedWeakHausdorff.{u}) :
    opFunctor.map (cgSingularOpIso.inv.app Y) ≫ cgSingularOpIso.inv.app Y =
      I.hom.app (cgSingular.obj Y) := by
  rw [← cancel_epi (I.inv.app (cgSingular.obj Y)), Iso.inv_hom_id_app, ← cgSingularOpIso_comp,
    Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id_app]
  rfl

private theorem unit_realizationOpIso (X : SSet.{u}) :
    cgGeometricRealizationAdjunction.unit.app X ≫ cgSingular.map (realizationOpIso.hom.app X) =
      I.inv.app X ≫ opFunctor.map (cgGeometricRealizationAdjunction.unit.app X.op) ≫
        cgSingularOpIso.inv.app (cgGeometricRealization.obj X.op) := by
  refine (Adjunction.unit_leftAdjointUniq_hom_app _ _ _).trans ?_
  simp [opRealizationAdjunction, Adjunction.ofNatIsoRight, Adjunction.comp]
  rfl

/-- The homeomorphism `|X| ≅ |Xᵒᵖ|` is an involution. -/
theorem realizationOpIso_comp (X : SSet.{u}) :
    realizationOpIso.hom.app X ≫ realizationOpIso.hom.app X.op =
      cgGeometricRealization.map (opFunctorCompOpFunctorIso.inv.app X) := by
  apply (cgGeometricRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    unit_realizationOpIso]
  have h₁ := cgSingularOpIso.inv.naturality (realizationOpIso.hom.app X.op)
  have h₂ := cgGeometricRealizationAdjunction.unit.naturality (I.inv.app X)
  have h₃ := I.inv.naturality (cgGeometricRealizationAdjunction.unit.app X.op.op)
  change opFunctor.map (Q.map _) ≫ cgSingularOpIso.inv.app (G.obj X.op.op) = _ ≫ Q.map _ at h₁
  change I.inv.app X ≫ _ = _ ≫ Q.map (G.map _) at h₂
  change _ ≫ I.inv.app (Q.obj (G.obj X.op.op)) = I.inv.app X.op.op ≫ _ at h₃
  have h₄ := unit_realizationOpIso X.op
  have h₅ : opFunctor.map (I.inv.app X.op) = I.inv.app X.op.op := rfl
  refine Eq.trans ?_ h₂
  rw [Category.assoc, Category.assoc]
  change _ ≫ _ ≫ _ ≫ Q.map (realizationOpIso.hom.app X.op) = _
  rw [← h₁, ← Functor.map_comp_assoc, h₄, Functor.map_comp,
    Functor.map_comp, h₅, Category.assoc, Category.assoc, cgSingularOpIso_inv_comp, ← Category.assoc
    (I.inv.app X.op.op)]
  refine congrArg (I.inv.app X ≫ ·) ?_
  refine (congrArg (· ≫ I.hom.app (Q.obj (G.obj X.op.op))) h₃.symm).trans ?_
  rw [Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-! ### The opposite of the opposite on mapping spaces -/

private theorem μ_opFunctor_comp (X T : SSet.{u}) :
    μ opFunctor X.op T.op ≫ opFunctor.map (μ opFunctor X T) ≫ I.hom.app (X ⊗ T) =
      I.hom.app X ⊗ₘ I.hom.app T := by
  apply CartesianMonoidalCategory.hom_ext
  · have h : opFunctor.map (opFunctor.map (fst X T)) ≫ I.hom.app _ =
        I.hom.app (X ⊗ T) ≫ fst X T := I.hom.naturality (fst X T)
    refine Eq.trans ?_ (tensorHom_fst _ _).symm
    rw [Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc, Functor.Monoidal.μ_fst,
      ← Category.assoc, Functor.Monoidal.μ_fst]
  · have h : opFunctor.map (opFunctor.map (snd X T)) ≫ I.hom.app _ =
        I.hom.app (X ⊗ T) ≫ snd X T := I.hom.naturality (snd X T)
    refine Eq.trans ?_ (tensorHom_snd _ _).symm
    rw [Category.assoc, Category.assoc, ← h, ← Functor.map_comp_assoc, Functor.Monoidal.μ_snd,
      ← Category.assoc, Functor.Monoidal.μ_snd]

private theorem op_op (X : SSet.{u}) : X.op.op = X := by
  refine CategoryTheory.Functor.ext (fun n ↦ rfl) fun n m f ↦ ?_
  change X.map (SimplexCategory.rev.map (SimplexCategory.rev.map f.unop)).op = _
  rw [SimplexCategory.rev_map_rev_map]
  rfl

private theorem eqToHom_op_op (X : SSet.{u}) (h : X.op.op = X) : eqToHom h = I.hom.app X := by
  apply NatTrans.ext
  funext n
  rw [eqToHom_app]
  rfl

private theorem uncurry_comp_eqToHom {X X' Y Y' T : SSet.{u}} (hX : X' = X) (hY : Y' = Y)
    (h : (ihom X').obj Y' = (ihom X).obj Y) (g : T ⟶ (ihom X').obj Y') :
    uncurry (g ≫ eqToHom h) = eqToHom hX.symm ▷ T ≫ uncurry g ≫ eqToHom hY := by
  subst hX hY
  simp

private theorem oppositeFunctionComplexMap_twice (X Y : SSet.{u})
    (h : (ihom X.op.op).obj Y.op.op = (ihom X).obj Y) :
    I.inv.app _ ≫ opFunctor.map (oppositeFunctionComplexMap X Y) ≫
      oppositeFunctionComplexMap X.op Y.op ≫ eqToHom h = 𝟙 _ := by
  apply uncurry_injective
  have hX : eqToHom (op_op X).symm = I.inv.app X := by
    rw [← cancel_mono (I.hom.app X), Iso.inv_hom_id_app, ← eqToHom_op_op X (op_op X),
      eqToHom_trans]
    rfl
  rw [← Category.assoc, ← Category.assoc, uncurry_comp_eqToHom (op_op X) (op_op Y), hX,
    eqToHom_op_op, Category.assoc, uncurry_natural_left, uncurry_oppositeFunctionComplexMap,
    oppositeFunctionComplexMap, uncurry_curry]
  have h₁ : opFunctor.map (opFunctor.map ((ihom.ev X).app Y)) ≫ I.hom.app Y =
      I.hom.app (X ⊗ (ihom X).obj Y) ≫ (ihom.ev X).app Y := I.hom.naturality ((ihom.ev X).app Y)
  have h₂ : X.op.op ◁ I.inv.app ((ihom X).obj Y) ≫
      (I.hom.app X ⊗ₘ I.hom.app ((ihom X).obj Y)) = I.hom.app X ▷ _ := by
    rw [tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
    exact (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)
  have h₃ : I.inv.app X ▷ (ihom X).obj Y ≫ I.hom.app X ▷ (ihom X).obj Y = 𝟙 _ := by
    rw [← comp_whiskerRight, Iso.inv_hom_id_app]
    exact id_whiskerRight _ _
  let H := (ihom X).obj Y
  have h₄ : μ opFunctor X.op H.op ≫ opFunctor.map (μ opFunctor X H) ≫ I.hom.app (X ⊗ H) =
      I.hom.app X ⊗ₘ I.hom.app H := μ_opFunctor_comp X H
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, h₁]
  change I.inv.app X ▷ H ≫ X.op.op ◁ I.inv.app H ≫ μ opFunctor X.op H.op ≫
    opFunctor.map (μ opFunctor X H) ≫ I.hom.app (X ⊗ H) ≫ (ihom.ev X).app Y = uncurry (𝟙 H)
  have h₅ : I.inv.app X ▷ H ≫ X.op.op ◁ I.inv.app H ≫ μ opFunctor X.op H.op ≫
      opFunctor.map (μ opFunctor X H) ≫ I.hom.app (X ⊗ H) = 𝟙 (X ⊗ H) := by
    rw [h₄]
    exact (congrArg (I.inv.app X ▷ H ≫ ·) h₂).trans h₃
  have h₆ := congrArg (· ≫ (ihom.ev X).app Y) h₅
  simp only [Category.assoc] at h₆
  refine h₆.trans ((Category.id_comp _).trans ?_)
  rw [uncurry_eq, MonoidalCategory.whiskerLeft_id]
  exact (Category.id_comp _).symm

/-! ### The opposite of the opposite on `Cat∞` -/

private abbrev OO (C : SmallQuasicategory.{u}) := oppositeQuasicategory (oppositeQuasicategory C)

private theorem eqToHom_homInclusion {C C' D D' : SmallQuasicategory.{u}} (hC : C' = C)
    (hD : D' = D) (h₁ : (C' ⟶[SSet.{u + 1}] D') = (C ⟶[SSet.{u + 1}] D))
    (h₂ : catInfinity.funSpace C' D' = catInfinity.funSpace C D) :
    eqToHom h₁ ≫ catInfinity.homInclusion C D = catInfinity.homInclusion C' D' ≫ eqToHom h₂ := by
  subst hC hD
  simp

/-- Passing twice to opposites is the identity on the mapping spaces of `Cat∞`. -/
private theorem oppositeMappingMap_twice (C D : SmallQuasicategory.{u})
    (h : (OO C ⟶[SSet.{u + 1}] OO D) = (C ⟶[SSet.{u + 1}] D)) :
    (I.inv.app _ ≫ opFunctor.map (oppositeMappingMap C D) ≫
      oppositeMappingMap (oppositeQuasicategory C) (oppositeQuasicategory D)) ≫ eqToHom h =
        𝟙 (C ⟶[SSet.{u + 1}] D) := by
  have hf : catInfinity.funSpace (OO C) (OO D) = catInfinity.funSpace C D :=
    congrArg₂ catInfinity.funSpace (oppositeQuasicategory_oppositeQuasicategory C)
      (oppositeQuasicategory_oppositeQuasicategory D)
  have h₀ : I.inv.app (catInfinity.funSpace C D) ≫ opFunctor.map (oppositeFunSpaceMap C D) ≫
      oppositeFunSpaceMap (oppositeQuasicategory C) (oppositeQuasicategory D) ≫ eqToHom hf =
        𝟙 _ := oppositeFunctionComplexMap_twice
          (catInfinity.lift C) (catInfinity.lift D) hf
  have h₁ : I.inv.app (C ⟶[SSet.{u + 1}] D) ≫
      opFunctor.map (opFunctor.map (catInfinity.homInclusion C D)) =
        catInfinity.homInclusion C D ≫ I.inv.app (catInfinity.funSpace C D) :=
    (I.inv.naturality _).symm
  rw [← cancel_mono (catInfinity.homInclusion C D), Category.assoc, Category.assoc,
    Category.assoc, eqToHom_homInclusion (oppositeQuasicategory_oppositeQuasicategory C)
      (oppositeQuasicategory_oppositeQuasicategory D) h hf,
    ← Category.assoc (oppositeMappingMap _ _), oppositeMappingMap_homInclusion, Category.assoc,
    ← Functor.map_comp_assoc, oppositeMappingMap_homInclusion, Functor.map_comp, Category.assoc,
    ← Category.assoc, h₁, Category.assoc, h₀]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem unit_eqToHom {K K' : SSet.{u}} (h : K' = K)
    (h' : cgSingular.obj (cgGeometricRealization.obj K') =
      cgSingular.obj (cgGeometricRealization.obj K)) :
    cgGeometricRealizationAdjunction.unit.app K' ≫ eqToHom h' =
      eqToHom h ≫ cgGeometricRealizationAdjunction.unit.app K := by
  subst h
  simp

/-- The strict opposite functor on the singular form of `Cat∞` is an involution on `Cat∞`. -/
theorem catInfinityUnit_singularOpposite_twice :
    catInfinityUnit ≫ singularOpposite ≫ singularOpposite = catInfinityUnit.{u} := by
  refine EnrichedFunctor.ext SSet.{u + 1}
    (fun C ↦ oppositeQuasicategory_oppositeQuasicategory C) fun C D ↦ ?_
  let C' : SmallQuasicategory.{u} := C
  let D' : SmallQuasicategory.{u} := D
  let K : SSet.{u + 1} := C' ⟶[SSet.{u + 1}] D'
  let m := oppositeMappingMap C' D'
  let m' := oppositeMappingMap (oppositeQuasicategory C') (oppositeQuasicategory D')
  let R := cgGeometricRealization.{u + 1}
  have h₁ : (realizationOpIso.hom.app K ≫ R.map m) ≫ realizationOpIso.hom.app _ ≫ R.map m' =
      R.map (I.inv.app K ≫ opFunctor.map m ≫ m') := by
    have h := realizationOp_naturality m
    rw [Category.assoc, ← Category.assoc (R.map m), h, Category.assoc, ← Category.assoc,
      realizationOpIso_comp, ← Functor.map_comp, ← Functor.map_comp]
  have h₂ := cgGeometricRealizationAdjunction.unit.naturality (I.inv.app K ≫ opFunctor.map m ≫ m')
  have hK : (OO C' ⟶[SSet.{u + 1}] OO D') = K :=
    congrArg₂ (fun A B : SmallQuasicategory.{u} ↦ (A ⟶[SSet.{u + 1}] B))
      (oppositeQuasicategory_oppositeQuasicategory C')
      (oppositeQuasicategory_oppositeQuasicategory D')
  have h₃ := unit_eqToHom hK (congrArg (fun A ↦ cgSingular.obj (R.obj A)) hK)
  have h₄ := oppositeMappingMap_twice C' D' hK
  change (cgGeometricRealizationAdjunction.unit.app K ≫
    cgSingular.map (realizationOpIso.hom.app K ≫ R.map m) ≫
      cgSingular.map (realizationOpIso.hom.app _ ≫ R.map m')) ≫ eqToHom _ =
        cgGeometricRealizationAdjunction.unit.app K
  rw [← Functor.map_comp, h₁]
  refine (congrArg (· ≫ eqToHom _) h₂.symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₃).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₄).trans ?_)
  exact Category.id_comp _

/-- The functor `C ↦ Cᵒᵖ` on `Cat∞` is an involution up to homotopy. -/
theorem catInfinityOpposite_comp_catInfinityOpposite :
    AreHomotopic (catInfinityOpposite.{u} ≫ catInfinityOpposite) (𝟙 _) := by
  obtain ⟨g, hg₁, -⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    catInfinityUnit_equivalence.{u}
  have h₁ : AreHomotopic (simplicialNerveFunctor.map catInfinityUnit.{u} ≫ g) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hg₁
  have h₂ := catInfinityOpposite_unit.{u}.comp_left catInfinityOpposite
  have h₃ := catInfinityOpposite_unit.{u}.comp_right (simplicialNerveFunctor.map singularOpposite)
  have h₄ : (simplicialNerveFunctor.map catInfinityUnit ≫
      simplicialNerveFunctor.map singularOpposite) ≫ simplicialNerveFunctor.map singularOpposite =
        simplicialNerveFunctor.map catInfinityUnit.{u} := by
    rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      catInfinityUnit_singularOpposite_twice]
  rw [h₄, Category.assoc] at h₃
  have h₅ := (h₂.trans h₃).comp_right g
  have h₆ := h₁.comp_left (catInfinityOpposite.{u} ≫ catInfinityOpposite)
  simp only [Category.assoc, Category.comp_id] at h₅ h₆
  exact (h₆.symm.trans h₅).trans h₁

end

end HigherToposTheory
