module

public import HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
public import HigherToposTheory.Chapter4.StrictDiagramConeNerves
public import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
import all HigherToposTheory.Chapter4.StrictDiagramConeNerves
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter1.DiscreteSpaces

/-!
# Ordinary cocones as strict enriched cocones on the discrete index

HTT Theorem 4.2.4.1 is stated for strict simplicial cocones. HTT Corollary
4.2.4.8 applies it to an ordinary diagram `F : I ⥤ C` and an ordinary cocone,
regarded through the discrete simplicial enrichment of `I`.

* `underlyingFunctor E`: the ordinary functor of a simplicial functor.
* `ordinaryStrictCocone c`: an ordinary cocone `c` on `F : I ⥤ C` as a strict
  enriched cocone on `ordinaryFunctorEnriched F`, with the same apex and legs.
* `ordinaryStrictCocone_nerve`: its coherent nerve, precomposed with the
  comparison of the ordinary nerve of `I` with the coherent nerve of the
  discrete enrichment, is the ordinary nerve of the cone extension of `c`
  followed by `ordinaryToSimplicialNerve C`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory

universe u v w

noncomputable section

section Underlying

variable {C₁ : Type u} [Category.{v} C₁] [SimplicialCategory C₁]
  {C₂ : Type w} [Category.{v} C₂] [SimplicialCategory C₂]

/-- The ordinary functor underlying a simplicial functor. -/
@[expose] def underlyingFunctor (E : EnrichedFunctor SSet.{v} C₁ C₂) : C₁ ⥤ C₂ where
  obj := E.obj
  map {x y} f := (eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} f ≫ E.map x y)
  map_id x := by
    apply (eHomEquiv SSet.{v}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id, eHomEquiv_id, E.map_id]
  map_comp {x y z} f g := by
    apply (eHomEquiv SSet.{v}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, eHomEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Category.assoc, Category.assoc, E.map_comp,
      tensorHom_comp_tensorHom_assoc]

theorem eHomEquiv_underlyingFunctor_map (E : EnrichedFunctor SSet.{v} C₁ C₂) {x y : C₁}
    (f : x ⟶ y) :
    eHomEquiv SSet.{v} ((underlyingFunctor E).map f) = eHomEquiv SSet.{v} f ≫ E.map x y :=
  Equiv.apply_symm_apply _ _

/-- An ordinary chain followed by a simplicial functor is the chain of the
underlying ordinary functor. -/
theorem ordinaryChainSimplex_comp (E : EnrichedFunctor SSet.{v} C₁ C₂) {n : ℕ}
    (σ : ComposableArrows C₁ n) :
    (ordinaryChainSimplex σ).comp SSet.{v} E = ordinaryChainSimplex (σ ⋙ underlyingFunctor E) := by
  refine EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun i j ↦ ?_
  change ((ordinaryChainSimplex σ).map i j ≫ E.map _ _) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  by_cases h : i.as.down ≤ j.as.down
  · rw [ordinaryChainSimplex_map _ i j h, ordinaryChainSimplex_map _ i j h]
    change toUnit _ ≫ eHomEquiv SSet.{v} (σ.map (homOfLE h)) ≫ E.map _ _ = _
    exact congrArg (toUnit _ ≫ ·) (eHomEquiv_underlyingFunctor_map E (σ.map (homOfLE h))).symm
  · exact eq_of_map_to_downwardHom (i := i) (j := j) (lt_of_not_ge h) (𝟙 _) _ _

/-- The ordinary-to-coherent nerve comparison is natural in simplicial functors. -/
@[reassoc]
theorem ordinaryToSimplicialNerve_comp_map {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (E : EnrichedFunctor SSet.{v} C₁ D) :
    ordinaryToSimplicialNerve C₁ ≫ SimplicialNerve.map E =
      nerveMap (underlyingFunctor E) ≫ ordinaryToSimplicialNerve D := by
  ext n σ
  exact ordinaryChainSimplex_comp E σ

end Underlying

section Cocone

set_option backward.isDefEq.respectTransparency false

/-- The discrete simplicial enrichment of an ordinary small category, as a
simplicial category on the same objects. -/
abbrev DiscreteSimplicialIndex (I : Type u) [SmallCategory I] : Type u :=
  ForgetEnrichment SSet.{u} (discreteSimplicialCategory (Cat.of I))

variable {I : Type u} [SmallCategory I] {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- An ordinary diagram as a simplicial functor on the discrete enrichment. -/
abbrev discreteIndexEnriched (F : I ⥤ C) :
    EnrichedFunctor SSet.{u} (DiscreteSimplicialIndex I) C :=
  ordinaryFunctorEnriched F

/-- An ordinary cocone as a strict enriched cocone on the discrete simplicial
index: the same apex, and every leg is the original leg as a point of its
simplicial Hom. -/
@[expose] def ordinaryStrictCocone {F : I ⥤ C} (c : Cocone F) :
    StrictEnrichedCocone (discreteIndexEnriched F) where
  pt := c.pt
  leg x := eHomEquiv SSet.{u} (c.ι.app x)
  compatibility x y := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, ⟨⟩⟩
    have hn : F.map f ≫ c.ι.app y = c.ι.app x :=
      (c.ι.naturality f).trans (Category.comp_id (c.ι.app x))
    have h := congrArg (eHomEquiv SSet.{u}) hn
    rw [eHomEquiv_comp] at h
    exact ConcreteCategory.congr_hom (congr_app h d) PUnit.unit

@[simp] theorem ordinaryStrictCocone_pt {F : I ⥤ C} (c : Cocone F) :
    (ordinaryStrictCocone c).pt = c.pt := rfl

theorem ordinaryStrictCocone_leg {F : I ⥤ C} (c : Cocone F) (x : I) :
    (ordinaryStrictCocone c).leg x = eHomEquiv SSet.{u} (c.ι.app x) := rfl

/-- The ordinary category underlying the enriched join of the discrete
index with the point. -/
private abbrev ConeJoin (I : Type u) [SmallCategory I] : Type u :=
  ForgetEnrichment SSet.{u}
    (EnrichedJoin (DiscreteSimplicialIndex I) StrictEnrichedCocone.ApexPoint.{u, u})

private def apexPt : StrictEnrichedCocone.ApexPoint.{u, u} := (PUnit.unit : PUnit.{u + 1})

private abbrev joinLeft (I : Type u) [SmallCategory I] :
    EnrichedFunctor SSet.{u} (DiscreteSimplicialIndex I) (ConeJoin I) :=
  EnrichedJoin.inclLeft SSet.{u} (DiscreteSimplicialIndex I) StrictEnrichedCocone.ApexPoint.{u, u}

private abbrev joinRight (I : Type u) [SmallCategory I] :
    EnrichedFunctor SSet.{u} StrictEnrichedCocone.ApexPoint.{u, u} (ConeJoin I) :=
  EnrichedJoin.inclRight SSet.{u} (DiscreteSimplicialIndex I) StrictEnrichedCocone.ApexPoint.{u, u}

/-- The ordinary right cone of `I` maps to the enriched join of the discrete
index with the point. -/
private def coneIndexFunctor (I : Type u) [SmallCategory I] : OrdinaryRightCone I ⥤ ConeJoin I :=
  Join.mkFunctor (DiscreteIndex.forget (joinLeft I))
    ((Functor.const _).obj ((joinRight I).obj apexPt))
    { app := fun _ ↦ (eHomEquiv SSet.{u}).symm (toUnit _)
      naturality := fun _ _ _ ↦ by
        apply (eHomEquiv SSet.{u}).injective
        exact ((EnrichedJoin.simplicialPresentation _ _).forward _ _).hom_ext _ _ }

/-- The comparison of the ordinary nerve with the coherent nerve of the discrete
enrichment, with target the simplicial category `DiscreteSimplicialIndex I`. -/
abbrev discreteIndexNerveMap (I : Type u) [SmallCategory I] :
    nerve I ⟶ SimplicialNerve (DiscreteSimplicialIndex I) :=
  nerveToDiscreteSimplicialNerve I

private theorem joinLeft_eq :
    joinLeft I = discreteIndexEnriched (OrdinaryRightCone.incl I ⋙ coneIndexFunctor I) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply DiscreteIndex.point_ext
  intro f
  have h : DiscreteIndex.point f ≫
      (ordinaryFunctorEnriched (OrdinaryRightCone.incl I ⋙ coneIndexFunctor I)).map x y =
      eHomEquiv SSet.{u} ((OrdinaryRightCone.incl I ⋙ coneIndexFunctor I).map f) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    cases t
    rfl
  exact (Equiv.apply_symm_apply _ _).symm.trans h.symm

private theorem nerve_joinLeft :
    discreteIndexNerveMap I ≫ SimplicialNerve.map (joinLeft I) =
      nerveMap (OrdinaryRightCone.incl I) ≫ nerveMap (coneIndexFunctor I) ≫
        ordinaryToSimplicialNerve (ConeJoin I) := by
  ext n σ
  change (discreteNerveChain σ).comp SSet.{u} (joinLeft I) =
    ordinaryChainSimplex (σ ⋙ OrdinaryRightCone.incl I ⋙ coneIndexFunctor I)
  rw [joinLeft_eq]
  exact discreteNerveChain_comp_enriched _ σ

private theorem nerve_joinRight :
    StrictEnrichedCocone.nerveApexIso.{u, u}.hom ≫ SimplicialNerve.map (joinRight I) =
      (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex I)) :
        Δ[0] ⟶ nerve (OrdinaryRightCone I)) ≫ nerveMap (coneIndexFunctor I) ≫
        ordinaryToSimplicialNerve (ConeJoin I) := by
  apply SSet.yonedaEquiv.injective
  apply (simplicialNerveVertexEquiv _).injective
  rfl

/-- The comparison of the simplicial join of the ordinary nerve and a point
with the coherent nerve of the enriched join factors through the ordinary nerve
of the ordinary right cone. -/
private theorem join_comparison :
    simplicialJoinBifunctor.map (discreteIndexNerveMap I ×ₘ
        StrictEnrichedCocone.nerveApexIso.{u, u}.hom) ≫
      (simplicialNerveJoinIso (DiscreteSimplicialIndex I) StrictEnrichedCocone.ApexPoint.{u, u}).inv =
      (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (coneIndexFunctor I) ≫
        ordinaryToSimplicialNerve (ConeJoin I) := by
  have h : UniqueMixedSimplices
      (discreteIndexNerveMap I ≫ SimplicialNerve.map (joinLeft I))
      (StrictEnrichedCocone.nerveApexIso.{u, u}.hom ≫ SimplicialNerve.map (joinRight I)) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_simplicialNerve (joinLeft I) (joinRight I)
        (EnrichedJoin.simplicialPresentation _ _).forward
        (x ≫ discreteIndexNerveMap I) (y ≫ StrictEnrichedCocone.nerveApexIso.{u, u}.hom)
  refine h.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · refine ((reassoc_of% (simplicialJoinInl_naturality (discreteIndexNerveMap I)
      StrictEnrichedCocone.nerveApexIso.{u, u}.hom)) _).trans ?_
    exact congrArg (discreteIndexNerveMap I ≫ ·) (simplicialNerveJoinIso_inl _ _)
  · refine ((reassoc_of% (simplicialJoinInr_naturality (discreteIndexNerveMap I)
      StrictEnrichedCocone.nerveApexIso.{u, u}.hom)) _).trans ?_
    exact congrArg (StrictEnrichedCocone.nerveApexIso.{u, u}.hom ≫ ·) (simplicialNerveJoinIso_inr _ _)
  · rw [nerve_joinLeft]
    exact OrdinaryRightCone.nerveIso_inv_base_assoc I _
  · rw [nerve_joinRight]
    exact OrdinaryRightCone.nerveIso_inv_apex_assoc I _

/-- The cone index functor followed by the ordinary functor underlying the join
extension of `ordinaryStrictCocone c` is the ordinary cone extension of `c`. -/
private theorem coneIndexFunctor_comp_extension {F : I ⥤ C} (c : Cocone F) :
    coneIndexFunctor I ⋙ underlyingFunctor (C₁ := ConeJoin I)
      ((ordinaryStrictCocone c).extension StrictEnrichedCocone.ApexPoint.{u, u}) =
      ordinaryRightConeExtension c := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
  induction f using Join.homInduction with
  | left x y f =>
    change _ = 𝟙 _ ≫ F.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply (eHomEquiv SSet.{u}).injective
    refine (eHomEquiv_underlyingFunctor_map (C₁ := ConeJoin I) (C₂ := C)
      ((ordinaryStrictCocone c).extension StrictEnrichedCocone.ApexPoint.{u, u})
      ((coneIndexFunctor I).map ((Join.inclLeft _ _).map f))).trans ?_
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    cases t
    rfl
  | right x y g =>
    change (underlyingFunctor (C₁ := ConeJoin I)
      ((ordinaryStrictCocone c).extension StrictEnrichedCocone.ApexPoint.{u, u})).map (𝟙 _) =
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  | edge x d =>
    change _ = 𝟙 _ ≫ c.ι.app x ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply (eHomEquiv SSet.{u}).injective
    refine (eHomEquiv_underlyingFunctor_map (C₁ := ConeJoin I) (C₂ := C)
      ((ordinaryStrictCocone c).extension StrictEnrichedCocone.ApexPoint.{u, u})
      ((coneIndexFunctor I).map (Join.edge x d))).trans ?_
    change toUnit (𝟙_ SSet.{u}) ≫ eHomEquiv SSet.{u} (c.ι.app x) = _
    rw [CartesianMonoidalCategory.toUnit_unit, Category.id_comp]
    rfl

/-- **Ordinary cocones as strict enriched cocones.** The coherent nerve of
`ordinaryStrictCocone c`, precomposed with the comparison of the ordinary nerve
of `I` with the coherent nerve of its discrete enrichment, is the ordinary nerve
of the cone extension of `c` followed by the ordinary-to-coherent comparison
of `C`. -/
theorem ordinaryStrictCocone_nerve {F : I ⥤ C} (c : Cocone F) :
    simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫ (ordinaryStrictCocone c).nerve =
      (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (ordinaryRightConeExtension c) ≫
        ordinaryToSimplicialNerve C := by
  let ext : EnrichedFunctor SSet.{u} (ConeJoin I) C :=
    (ordinaryStrictCocone c).extension StrictEnrichedCocone.ApexPoint.{u, u}
  have e1 : simplicialJoinBifunctor.map (discreteIndexNerveMap I ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
      simplicialJoinBifunctor.map (𝟙 (SimplicialNerve (DiscreteSimplicialIndex I)) ×ₘ
        StrictEnrichedCocone.nerveApexIso.{u, u}.hom) =
      simplicialJoinBifunctor.map
        (discreteIndexNerveMap I ×ₘ StrictEnrichedCocone.nerveApexIso.{u, u}.hom) :=
    (simplicialJoinBifunctor.map_comp _ _).symm.trans
      (congrArg simplicialJoinBifunctor.map
        (Prod.hom_ext (Category.comp_id _) (Category.id_comp _)))
  calc simplicialRightConeFunctor.map (discreteIndexNerveMap I) ≫ (ordinaryStrictCocone c).nerve
      = (simplicialJoinBifunctor.map (discreteIndexNerveMap I ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          simplicialJoinBifunctor.map (𝟙 (SimplicialNerve (DiscreteSimplicialIndex I)) ×ₘ
            StrictEnrichedCocone.nerveApexIso.{u, u}.hom)) ≫
          (simplicialNerveJoinIso (DiscreteSimplicialIndex I)
            StrictEnrichedCocone.ApexPoint.{u, u}).inv ≫ SimplicialNerve.map ext :=
        (Category.assoc _ _ _).symm
    _ = (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (coneIndexFunctor I) ≫
          ordinaryToSimplicialNerve (ConeJoin I) ≫ SimplicialNerve.map ext :=
        (congrArg (· ≫ _) e1).trans ((reassoc_of% (join_comparison (I := I))) _)
    _ = (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (coneIndexFunctor I) ≫
          nerveMap (underlyingFunctor ext) ≫ ordinaryToSimplicialNerve C :=
        congrArg (fun t ↦ (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (coneIndexFunctor I) ≫ t)
          (ordinaryToSimplicialNerve_comp_map ext)
    _ = (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap (coneIndexFunctor I ⋙ underlyingFunctor ext) ≫
          ordinaryToSimplicialNerve C := rfl
    _ = _ :=
        congrArg (fun G ↦ (OrdinaryRightCone.nerveIso I).inv ≫ nerveMap G ≫ ordinaryToSimplicialNerve C)
          (coneIndexFunctor_comp_extension c)

end Cocone

end

end HigherToposTheory
