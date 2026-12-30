module

public import HigherToposTheory.Chapter6.LocalModelStructure.ProjectivePresheafComparison
public import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.SpacesEdgeTransport
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Restriction of objectwise Kan strict diagrams on `Cᵒᵖ`

For an ordinary small category `C`, the literal restriction of
[HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276) along
`C[N(Cᵒᵖ)] → Cᵒᵖ` is defined on the coherent nerve of all strict diagrams `Cᵒᵖ → Kan`, not only
on the projectively bifibrant ones. This file shows that it sends every edge whose components are
weak homotopy equivalences to an equivalence of `Fun(N(Cᵒᵖ), N(Kan))`. This is the hypothesis on
the comparison map in the principle of
[HTT Remark 4.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276)
(`HigherToposTheory.ModelStructureChange`).

The value of the restriction of an edge at a vertex `c` of `N(Cᵒᵖ)` is the evaluation of the edge
along the degenerate edge at `c`, whose underlying map is the component at `c`.

* `objectwiseKan`, `objectwiseRestriction`: the objectwise Kan strict diagrams and the restriction.
* `objectwiseRestriction_pointwise`, `kanEdgeMap_evaluate`: the value at a vertex.
* `isEquivalenceEdge_kanNerve`: an edge of `N(Kan)` whose underlying map is a weak homotopy
  equivalence is an equivalence.
* `isEquivalenceEdge_objectwiseRestriction`: the main statement.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet MonoidalClosed Opposite
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] kanQuillenModelCategory

/-- A map of Kan complexes gives an equivalence of `S` exactly when it is a weak homotopy
equivalence. -/
theorem isIso_homMk_spacesEdgeOfHom_iff {X Y : KanCat.{u}} (f : X ⟶ Y) :
    IsIso (SSet.HomotopyCategory.homMk (spacesEdgeOfHom f)) ↔
      simplicialGeometricWeakEquivalences f.hom := by
  have := X.property
  have := Y.property
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan, ← isTruncatedKanMap_neg_two_iff,
    ← isTruncatedMorphism_spacesEdge_iff, isTruncatedMorphism_neg_two_iff_isIso,
    spacesEdge_eq_spacesEdgeOfHom]
  rfl

/-- An edge of `S` whose underlying map is a weak homotopy equivalence is an equivalence. -/
theorem isIso_homMk_spaces_of_weq {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (h : simplicialGeometricWeakEquivalences (spacesHom e).hom) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨Y, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  rw [← spacesEdgeOfHom_spacesHom e]
  exact (isIso_homMk_spacesEdgeOfHom_iff _).2 h

/-- The underlying map of simplicial sets of an edge of the coherent nerve of a full
subcategory of simplicial sets. -/
def kanEdgeMap {Q : ObjectProperty SSet.{u}} (s : (enrichedNerve Q.FullSubcategory) _⦋1⦌) :
    (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj ⟶ (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj :=
  (eHomEquiv SSet.{u} (C := SSet.{u})).symm (ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s))

/-- An edge of `N((SSet)°)` whose underlying map is a weak homotopy equivalence is an
equivalence. The nerve is the ∞-category of spaces. -/
theorem isEquivalenceEdge_kanNerve
    (s : (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) _⦋1⦌)
    (hs : simplicialGeometricWeakEquivalences (kanEdgeMap s)) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm s) := by
  suffices H : ∀ (Q : ObjectProperty SSet.{u}) (_ : Q = fun X ↦ X.KanComplex)
      (s : (enrichedNerve Q.FullSubcategory) _⦋1⦌), simplicialGeometricWeakEquivalences (kanEdgeMap s) →
        IsEquivalenceEdge (SSet.yonedaEquiv.symm s) from
    H _ LocalModelStructure.bifibrantObjects_top_eq s hs
  intro Q hQ s hs
  subst hQ
  let s' : spaces.{u} _⦋1⦌ := by with_unfolding_all exact s
  have he : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' s')) :=
    isIso_homMk_spaces_of_weq _ (by with_unfolding_all exact hs)
  have h2 : IsEquivalenceEdge (SSet.yonedaEquiv.symm s') :=
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _).symm he
  with_unfolding_all exact h2

variable (C : Type u) [SmallCategory C]

/-- The strict diagrams `Cᵒᵖ → SSet` whose values are Kan complexes. -/
abbrev objectwiseKan : ObjectProperty (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u}) :=
  fun F ↦ ∀ X, bifibrantObjects (⊤ : ObjectProperty SSet.{u}) (F.toEnrichedFunctor.obj X)

/-- The literal restriction along `C[N(Cᵒᵖ)] → Cᵒᵖ` on objectwise Kan strict diagrams. -/
def objectwiseRestriction :
    enrichedNerve (objectwiseKan C).FullSubcategory ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ))
        (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :=
  restriction (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤) (fun F X ↦ F.property X)
    (coherentRealizationOrdinaryAugmentation Cᵒᵖ)

/-- The value at a vertex `v` of the restriction of an edge is its evaluation along the
degenerate edge at `v`. -/
theorem objectwiseRestriction_pointwise
    (a : (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKan C).FullSubcategory)
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋0⦌) :
    CartesianMonoidalCategory.lift (SSet.const v) (𝟙 _) ≫ uncurry (a ≫ objectwiseRestriction C) =
      SSet.yonedaEquiv.symm (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F X ↦ F.property X) (SSet.yonedaEquiv a)
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ _)).down)) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, uncurry_natural_left, objectwiseRestriction, uncurry_restriction]
  have hu : coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation Cᵒᵖ) =
      nerveToDiscreteSimplicialNerve Cᵒᵖ := Equiv.apply_symm_apply _ _
  rw [hu]
  simp only [SSet.yonedaEquiv_comp]
  rfl

/-- The component at `X` of the morphism of strict diagrams underlying an edge. -/
def strictEdgeComponent (s : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌)
    (X : presheafIndex C) :
    (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨0⟩⟩)).obj.toEnrichedFunctor.obj X ⟶
      (ForgetEnrichment.to SSet.{u} (s.obj ⟨⟨1⟩⟩)).obj.toEnrichedFunctor.obj X :=
  (eHomEquiv SSet.{u} (C := SSet.{u})).symm (ForgetEnrichment.homTo SSet.{u}
    (simplicialNerveEdgeHom s) ≫ (diagramHomIso _ _).hom ≫ homApp _ _ X)

/-- The evaluation of an edge along a degenerate edge at `v` has the component at `v` as its
underlying map. -/
theorem kanEdgeMap_evaluate
    (α : (enrichedNerve (objectwiseKan C).FullSubcategory) _⦋1⦌)
    (v : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)) _⦋0⦌) :
    kanEdgeMap (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F X ↦ F.property X) α
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌)
          (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ _)).down)) =
      strictEdgeComponent C α (v.down.obj 0) := by
  apply (eHomEquiv SSet.{u} (C := SSet.{u})).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  have h1 : ∀ (B : Type (u + 1)) [EnrichedCategory SSet.{u} B]
      (s : (SimplicialNerve (ForgetEnrichment SSet.{u} B)) _⦋1⦌),
      ForgetEnrichment.homTo SSet.{u} (simplicialNerveEdgeHom s) =
        eHomEquiv SSet.{u} thickenedIntervalPath ≫ s.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    fun _ _ s ↦ eHomEquiv_thickeningFunctorHom s _
  refine (h1 _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) (h1 _ α)).symm)
  ext n x
  let G := (ForgetEnrichment.to SSet.{u} (α.obj ⟨⟨1⟩⟩)).obj.toEnrichedFunctor
  let X : presheafIndex C := v.down.obj 0
  let px := (eHomEquiv SSet.{u} (thickenedIntervalPath.{u})).app n x
  refine (evaluate_map_app (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
    (fun F X ↦ F.property X) α _ ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ n px).trans ?_
  have hb : (((nerveToDiscreteSimplicialNerve Cᵒᵖ).app (op ⦋1⦌)
      (SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{u + 1}) ⟶ _)).down).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px =
      idAt n (A := presheafIndex C) X := by
    change v.down.map _ = 𝟙 _
    exact v.down.map_id _
  have hG : (G.map X X).app n (idAt n X) = idAt n (G.obj X) :=
    congr($(G.map_id X).app n PUnit.unit)
  have hc : ∀ (B : SSet.{u}) (a : (EnrichedCategory.Hom (V := SSet.{u}) B (G.obj X)).obj n),
      compAt a (idAt n (G.obj X)) = a := fun B a ↦ congr($(e_comp_id SSet.{u} B (G.obj X)).app n a)
  erw [hb, hG, hc]
  exact (congr($(diagramHomIso_hom_app (ForgetEnrichment.to SSet.{u} (α.obj ⟨⟨0⟩⟩)).obj
    (ForgetEnrichment.to SSet.{u} (α.obj ⟨⟨1⟩⟩)).obj X).app n
      ((α.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app n px))).symm

/-- Composing an equivalence edge with a map of quasicategories gives an equivalence edge. -/
theorem isEquivalenceEdge_comp {X Y : SSet.{u + 1}} [Y.Quasicategory] (a : (Δ[1] : SSet.{u + 1}) ⟶ X)
    (g : X ⟶ Y) (h : IsEquivalenceEdge a) : IsEquivalenceEdge (a ≫ g) := by
  have : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv a))) := h
  have h' : IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv a)).map g)) :=
    (mapHomotopyCategory g).map_isIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv a)))
  exact isIso_homMk_of_edge_eq ((Edge.mk' (SSet.yonedaEquiv a)).map g) _
    (SSet.yonedaEquiv_comp a g).symm h'

/-- The coherent nerve of the Kan complexes is a quasicategory. -/
instance kanBifibrantNerve_quasicategory :
    (enrichedNerve (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory).Quasicategory := by
  have (X Y : ForgetEnrichment SSet.{u} (bifibrantObjects (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :
      (X ⟶[SSet.{u}] Y).KanComplex := by
    have : (ForgetEnrichment.to SSet.{u} Y).obj.KanComplex := by
      exact (congrFun bifibrantObjects_top_eq _).mp (ForgetEnrichment.to SSet.{u} Y).property
    exact inferInstanceAs ((ihom (ForgetEnrichment.to SSet.{u} X).obj).obj
      (ForgetEnrichment.to SSet.{u} Y).obj).KanComplex
  exact SimplicialNerve.quasicategory _

/-- The restriction from objectwise Kan strict diagrams takes an edge whose components are weak
homotopy equivalences to an equivalence of `Fun(N(Cᵒᵖ), N(Kan))`. -/
theorem isEquivalenceEdge_objectwiseRestriction
    (a : (Δ[1] : SSet.{u + 1}) ⟶ enrichedNerve (objectwiseKan C).FullSubcategory)
    (ha : ∀ X : presheafIndex C,
      simplicialGeometricWeakEquivalences (strictEdgeComponent C (SSet.yonedaEquiv a) X)) :
    IsEquivalenceEdge (a ≫ objectwiseRestriction C) := by
  rw [isEquivalenceEdge_iff_pointwise]
  intro v
  rw [objectwiseRestriction_pointwise]
  apply isEquivalenceEdge_kanNerve
  rw [kanEdgeMap_evaluate]
  exact ha _

end

end HigherToposTheory.LocalModelStructure
