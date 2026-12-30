module

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter7.ToposShape.PowerShape
import HigherToposTheory.Chapter7.ToposShape.CoherentShapeComparison

/-!
# The coherent shape ∞-functor on `RTop` and `RTop_{/𝒮}` separates `𝒮` from `𝒮 × 𝒮`

Concrete moving witnesses exercising the coherent ∞-functors

* `shapeOverSpaces : rTopOverSpaces ⟶ proSpacesLifted`
* `coherentShapeFunctor : rTop ⟶ proSpacesLifted`

constructed for HTT Remark 7.1.6.6. The coherent shape functor sends `𝒮` to the final pro-space,
sends `𝒮 × 𝒮` to a non-final pro-space, sends the identity edge of `𝒮` to an equivalence in
`Pro(𝒮)`, and sends the non-trivial geometric morphism edge `𝒮 × 𝒮 ⟶ 𝒮` (both in `RTop` and lifted
to `RTop_{/𝒮}`) to a non-equivalence in `Pro(𝒮)`.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.ToposShape
open HigherToposTheory.ProperGeometricMorphisms Opposite SSet
open scoped Simplicial

namespace Examples.CoherentShapeFunctor

/-- Two factors. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- The final object of the homotopy category of pro-spaces. -/
noncomputable abbrev finalProSpace : proSpaces.{0}.HomotopyCategory :=
  HomotopyCategory.mk (proVertex (𝟙 spaces.{0}) isProSpace_id)

/-- The vertex of `RTop` given by the ∞-topos `𝒮`. -/
noncomputable abbrev spacesVertex : (rTop.{0} : SSet.{2}) _⦋0⦌ :=
  spacesRTopVertex.{0}

/-- The vertex of `RTop` given by the ∞-topos `𝒮 × 𝒮`. -/
noncomputable abbrev powerVertex : (rTop.{0} : SSet.{2}) _⦋0⦌ :=
  toposVertex (powerMorphism Two).sourceTopos

/-- The object `𝒮` in `hRTop`. -/
noncomputable abbrev spacesObj : (rTop.{0} : SSet.{2}).HomotopyCategory :=
  HomotopyCategory.mk spacesVertex

/-- The object `𝒮 × 𝒮` in `hRTop`. -/
noncomputable abbrev powerObj : (rTop.{0} : SSet.{2}).HomotopyCategory :=
  HomotopyCategory.mk powerVertex

/-- The concrete geometric-morphism edge `𝒮 × 𝒮 ⟶ 𝒮` in `RTop`. -/
noncomputable abbrev powerEdge : Edge powerVertex spacesVertex :=
  overSpacesEdge powerVertex

/-- The lifted edge in `RTop_{/𝒮}` over `powerEdge`. -/
noncomputable abbrev powerOverSpacesEdge :
    Edge (rTopOverSpacesSection.{0}.app (op ⦋0⦌) powerVertex)
      (rTopOverSpacesSection.{0}.app (op ⦋0⦌) spacesVertex) :=
  powerEdge.map rTopOverSpacesSection.{0}

/-- `coherentShapeFunctor` sends `𝒮` to the final pro-space. -/
theorem nonempty_coherentShapeFunctor_spaces_iso :
    Nonempty ((homotopyCategoryULiftDown.{2} proSpaces.{0}).obj
        ((mapHomotopyCategory coherentShapeFunctor.{0}).obj spacesObj) ≅
      finalProSpace) := by
  have : spaces.{0}.Quasicategory := quasicategory_of_isInfinityTopos isInfinityTopos_spaces
  let q := identityMorphism isInfinityTopos_spaces.{0}
  have h : SimplicialMap.IsFullyFaithful q.inverseImage := by
    refine q.adjunction.isFullyFaithful_iff_areHomotopic_id.2 ?_
    change AreHomotopic (𝟙 spaces.{0} ≫ 𝟙 spaces.{0}) (𝟙 spaces.{0})
    rw [Category.comp_id]
    exact .refl _
  exact ⟨(nonempty_coherentShapeFunctor_obj_iso q).some ≪≫
    ((nonempty_toposShape_iso_id_iff q).2 h).some⟩

/-- `coherentShapeFunctor` sends `𝒮 × 𝒮` to a pro-space which is not final. -/
theorem not_nonempty_coherentShapeFunctor_power_iso :
    ¬ Nonempty ((homotopyCategoryULiftDown.{2} proSpaces.{0}).obj
        ((mapHomotopyCategory coherentShapeFunctor.{0}).obj powerObj) ≅
      finalProSpace) := fun ⟨e⟩ ↦
  not_nonempty_toposShape_powerMorphism_iso_id Two
    ⟨(nonempty_coherentShapeFunctor_obj_iso (powerMorphism Two)).some.symm ≪≫ e⟩

/-- `coherentShapeFunctor` sends the geometric-morphism edge `𝒮 × 𝒮 ⟶ 𝒮` in `RTop` to a
non-isomorphism in `hPro(𝒮)`. -/
theorem not_isIso_coherentShapeFunctor_map_powerEdge :
    ¬ IsIso ((mapHomotopyCategory coherentShapeFunctor.{0}).map
      (HomotopyCategory.homMk powerEdge)) := by
  intro hIso
  have hDown : IsIso ((homotopyCategoryULiftDown.{2} proSpaces.{0}).map
      ((mapHomotopyCategory coherentShapeFunctor.{0}).map
        (HomotopyCategory.homMk powerEdge))) := inferInstance
  exact not_nonempty_coherentShapeFunctor_power_iso
    ⟨asIso ((homotopyCategoryULiftDown.{2} proSpaces.{0}).map
        ((mapHomotopyCategory coherentShapeFunctor.{0}).map
          (HomotopyCategory.homMk powerEdge))) ≪≫
      nonempty_coherentShapeFunctor_spaces_iso.some⟩

/-- `shapeOverSpaces` sends the lifted edge in `RTop_{/𝒮}` over `𝒮 × 𝒮 ⟶ 𝒮` to a
non-isomorphism in `hPro(𝒮)`. -/
theorem not_isIso_shapeOverSpaces_map_powerOverSpacesEdge :
    ¬ IsIso ((mapHomotopyCategory shapeOverSpaces.{0}).map
      (HomotopyCategory.homMk powerOverSpacesEdge)) := by
  intro hIso
  have hProj (x : (rTop.{0} : SSet.{2}) _⦋0⦌) :
      rTopOverSpacesProjection.{0}.app (op ⦋0⦌) (rTopOverSpacesSection.{0}.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app rTopOverSpacesSection_projection.{0} (op ⦋0⦌)) x
  have hShapeObj (x : (rTop.{0} : SSet.{2}) _⦋0⦌) :
      (shapeFunctor rTopOverSpacesProjection.{0}
          (fun v ↦ overSpacesMorphism (rTopOverSpacesProjection.{0}.app (op ⦋0⦌) v))).obj
        (HomotopyCategory.mk (rTopOverSpacesSection.{0}.app (op ⦋0⦌) x)) =
      shapeFunctorRTop.{0}.obj (HomotopyCategory.mk x) :=
    (shapeFunctor_obj_mk rTopOverSpacesProjection.{0} _ _).trans
      ((congrArg (fun z : (rTop.{0} : SSet.{2}) _⦋0⦌ ↦
        HomotopyCategory.mk (toposShape (overSpacesMorphism z))) (hProj x)).trans
        (shapeFunctorRTop_obj_mk x).symm)
  have hIsoDown : IsIso ((mapHomotopyCategory shapeOverSpaces.{0} ⋙
      homotopyCategoryULiftDown.{2} proSpaces.{0}).map
        (HomotopyCategory.homMk powerOverSpacesEdge)) :=
    show IsIso ((homotopyCategoryULiftDown.{2} proSpaces.{0}).map
      ((mapHomotopyCategory shapeOverSpaces.{0}).map
        (HomotopyCategory.homMk powerOverSpacesEdge))) from inferInstance
  let e1 : shapeFunctorRTop.{0}.obj powerObj ≅ shapeFunctorRTop.{0}.obj spacesObj :=
    eqToIso (hShapeObj powerVertex).symm ≪≫
      (shapeOverSpacesHomotopyIso.{0}.app _).symm ≪≫
      asIso ((mapHomotopyCategory shapeOverSpaces.{0} ⋙
        homotopyCategoryULiftDown.{2} proSpaces.{0}).map
          (HomotopyCategory.homMk powerOverSpacesEdge)) ≪≫
      shapeOverSpacesHomotopyIso.{0}.app _ ≪≫
      eqToIso (hShapeObj spacesVertex)
  exact not_nonempty_coherentShapeFunctor_power_iso
    ⟨coherentShapeFunctorHomotopyIso.{0}.app powerObj ≪≫ e1 ≪≫
      (coherentShapeFunctorHomotopyIso.{0}.app spacesObj).symm ≪≫
      nonempty_coherentShapeFunctor_spaces_iso.some⟩

/-- Positive contrast: `coherentShapeFunctor` sends the identity edge of `𝒮` to an isomorphism in
`hPro(𝒮)`. -/
theorem isIso_coherentShapeFunctor_map_idSpaces :
    IsIso ((mapHomotopyCategory coherentShapeFunctor.{0}).map
      (HomotopyCategory.homMk (Edge.id spacesVertex))) := by
  rw [HomotopyCategory.homMk_id, CategoryTheory.Functor.map_id]
  infer_instance

private theorem cast_powerMorphism_not_shapeEquivalence
    {X Y : SSet.{1}} (hY : Y = spaces.{0})
    (p : GeometricMorphism.{0, 1} X spaces.{0})
    (f : X ⟶ Y) (hf : AreHomotopic p.pushforward (f ≫ eqToHom hY))
    (hImpl : ∀ (p' : GeometricMorphism.{0, 1} X Y), AreHomotopic p'.pushforward f →
      ∀ (q' : GeometricMorphism.{0, 1} Y spaces.{0}), ¬ IsShapeEquivalence p' q') :
    ¬ IsShapeEquivalence p (identityMorphism isInfinityTopos_spaces.{0}) := by
  subst hY
  have hf' : AreHomotopic p.pushforward f := by
    simpa only [eqToHom_refl, Category.comp_id] using hf
  exact hImpl p hf' (identityMorphism isInfinityTopos_spaces.{0})

/-- The geometric morphism `overSpacesMorphism powerVertex : 𝒮 × 𝒮 ⟶ 𝒮` is not a shape
equivalence, witnessed via `isIso_coherentShapeFunctor_map_homMk_iff`. -/
theorem not_isShapeEquivalence_powerMorphism :
    ¬ IsShapeEquivalence (overSpacesMorphism powerVertex)
      (identityMorphism isInfinityTopos_spaces.{0}) :=
  cast_powerMorphism_not_shapeEquivalence vertexCarrier_spacesRTopVertex.{0}
    (overSpacesMorphism powerVertex) (edgePushforward powerEdge)
    (by rw [overSpacesMorphism_pushforward]; exact .refl _)
    (fun p' hp' q' hSE ↦
      not_isIso_coherentShapeFunctor_map_powerEdge
        ((isIso_coherentShapeFunctor_map_homMk_iff powerEdge p' hp' q').2 hSE))

/-- Any section `RTop ⟶ RTop_{/𝒮}` yields a coherent shape functor homotopic to
`coherentShapeFunctor`. -/
example {s : (rTop.{0} : SSet.{2}) ⟶ rTopOverSpaces.{0}}
    (hs : s ≫ rTopOverSpacesProjection = 𝟙 _) :
    AreHomotopic (s ≫ shapeOverSpaces.{0}) coherentShapeFunctor.{0} :=
  areHomotopic_coherentShapeFunctor_of_section hs

end Examples.CoherentShapeFunctor
