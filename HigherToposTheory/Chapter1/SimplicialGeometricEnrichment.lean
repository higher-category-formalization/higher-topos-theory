module

public import HigherToposTheory.Chapter1.RealizationProductProbes
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
public import LeanFormalizations.Quasicategories.EnrichedEquivalence
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import LeanFormalizations.Quasicategories.SimplicialComponentCategory

/-!
# Geometric homotopy enrichment of simplicial functors

[HTT Definition 1.2.10.1, p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
asks for full faithfulness after passing to H. We construct the actual H-enriched
functor using the localization of simplicial sets at maps inducing weak homotopy
equivalences of realizations ([p. 19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=37)).

The crucial input for monoidal localization is stability of this geometric
condition under products. Components commute with products at the simplicial
level. For the positive homotopy groups, pair based cubes and relative
homotopies using the inverse of the realization comparison. Its continuity
on these compact Hausdorff probes suffices.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd)
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Topology unitInterval

universe u v w

namespace HigherToposTheory
noncomputable section

variable {X X' Y Y' : SSet.{u}}

private theorem bijective_of_pointwise {α β : Type*} {f g : α → β}
    (hf : Function.Bijective f) (h : ∀ a, f a = g a) : Function.Bijective g :=
  funext h ▸ hf

private theorem components_tensor (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : simplicialGeometricWeakEquivalences f) (hg : simplicialGeometricWeakEquivalences g) :
    Function.Bijective (zerothHomotopyMap (toTop.map (f ⊗ₘ g)).hom) := by
  have hf' : Function.Bijective (mapπ₀ f) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components f hf)
  have hg' : Function.Bijective (mapπ₀ g) :=
    (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components g hg)
  have h : Function.Bijective (mapπ₀ (f ⊗ₘ g)) := by
    apply ((π₀ProdEquiv X' Y').bijective.of_comp_iff' _).1
    apply bijective_of_pointwise ((hf'.prodMap hg').comp (π₀ProdEquiv X Y).bijective)
    intro c
    induction c using π₀.rec with
    | mk z =>
      simp only [Function.comp_apply, π₀ProdEquiv_mk, mapπ₀_mk]
      rfl
  apply ((realizationComponentEquiv (X ⊗ Y)).bijective.of_comp_iff _).1
  exact bijective_of_pointwise ((realizationComponentEquiv _).bijective.comp h)
    (realizationComponentEquiv_naturality _)

/-- For every base point and positive degree, the two realized projections
jointly classify the based homotopy classes of cubes. -/
theorem realizedTensor_homotopyGroup_bijective (X Y : SSet.{u}) (z : |(X ⊗ Y)|) (n : ℕ) :
    Function.Bijective (fun p : π_ (n + 1) |(X ⊗ Y)| z ↦
      (homotopyGroupMap (toTop.map (fst X Y)).hom z n p,
       homotopyGroupMap (toTop.map (snd X Y)).hom z n p)) := by
  let e := realizationProductEquiv X Y
  have recover (a : |(X ⊗ Y)|) :
      e.symm (toTop.map (fst X Y) a, toTop.map (snd X Y) a) = a := by
    rw [← realizationProductEquiv_apply]
    exact e.symm_apply_apply a
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro p q h
    obtain ⟨F⟩ := Quotient.exact (congrArg Prod.fst h)
    obtain ⟨G⟩ := Quotient.exact (congrArg Prod.snd h)
    apply Quotient.sound
    exact ⟨{
      toFun := fun t ↦ e.symm (F t, G t)
      continuous_toFun := continuous_realizationProductEquiv_symm F.continuous G.continuous
      map_zero_left := fun t ↦
        (congrArg e.symm (Prod.ext (F.map_zero_left t) (G.map_zero_left t))).trans (recover (p t))
      map_one_left := fun t ↦
        (congrArg e.symm (Prod.ext (F.map_one_left t) (G.map_one_left t))).trans (recover (q t))
      prop' := fun s t ht ↦
        (congrArg e.symm (Prod.ext (F.eq_fst s ht) (G.eq_fst s ht))).trans (recover (p t)) }⟩
  · rintro ⟨a, b⟩
    obtain ⟨p⟩ := a
    obtain ⟨q⟩ := b
    let r : GenLoop (Fin (n + 1)) |(X ⊗ Y)| z :=
      ⟨⟨fun t ↦ e.symm (p t, q t),
        continuous_realizationProductEquiv_symm p.val.continuous q.val.continuous⟩,
        fun t ht ↦ (congrArg e.symm (Prod.ext (GenLoop.boundary p t ht)
          (GenLoop.boundary q t ht))).trans (recover z)⟩
    have hr (t : Fin (n + 1) → I) :
        (toTop.map (fst X Y) (r t), toTop.map (snd X Y) (r t)) = (p t, q t) := by
      rw [← realizationProductEquiv_apply]
      exact e.apply_symm_apply _
    refine ⟨⟦r⟧, Prod.ext ?_ ?_⟩
    · exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun t ↦ (Prod.mk.inj (hr t)).1)
    · exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun t ↦ (Prod.mk.inj (hr t)).2)

-- Compose the continuous maps before passing to groups, so both uses of
-- the projection formula keep the specified source base point.
private theorem bijective_of_projections {A B P Q : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P] [TopologicalSpace Q]
    (h : C(A, B)) (p : C(B, P)) (q : C(B, Q)) (z : A) (n : ℕ)
    (hb : Function.Bijective (fun a : π_ (n + 1) B (h z) ↦
      (homotopyGroupMap p (h z) n a, homotopyGroupMap q (h z) n a)))
    (ha : Function.Bijective (fun a : π_ (n + 1) A z ↦
      (homotopyGroupMap (p.comp h) z n a, homotopyGroupMap (q.comp h) z n a))) :
    Function.Bijective (homotopyGroupMap h z n) := by
  apply (hb.of_comp_iff' _).1
  apply bijective_of_pointwise ha
  rintro ⟨a⟩
  rfl

instance : simplicialGeometricWeakEquivalences.{u}.IsMultiplicative where
  id_mem X := by
    change IsWeakHomotopyEquivalence (toTop.map (𝟙 X)).hom
    rw [toTop.map_id, TopCat.hom_id]
    exact isWeakHomotopyEquivalence_id _
  comp_mem f g hf hg := by
    change IsWeakHomotopyEquivalence (toTop.map (f ≫ g)).hom
    rw [toTop.map_comp, TopCat.hom_comp]
    constructor
    · apply bijective_of_pointwise (hg.1.comp hf.1)
      intro a
      induction a with | mk a => rfl
    · intro x n
      apply bijective_of_pointwise ((hg.2 (toTop.map f x) n).comp (hf.2 x n))
      rintro ⟨p⟩
      rfl

/-- Product stability for the geometric weak equivalences of HTT p. 19. -/
theorem simplicialGeometricWeakEquivalences_tensor (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : simplicialGeometricWeakEquivalences f) (hg : simplicialGeometricWeakEquivalences g) :
    simplicialGeometricWeakEquivalences (f ⊗ₘ g) := by
  refine ⟨components_tensor f g hf hg, fun z n ↦ ?_⟩
  refine bijective_of_projections _ _ _ z n
    (realizedTensor_homotopyGroup_bijective X' Y' _ n) ?_
  rw [← TopCat.hom_comp, ← TopCat.hom_comp, ← toTop.map_comp, ← toTop.map_comp,
    tensorHom_fst, tensorHom_snd, toTop.map_comp, toTop.map_comp,
    TopCat.hom_comp, TopCat.hom_comp]
  apply bijective_of_pointwise (((hf.2 (toTop.map (fst X Y) z) n).prodMap
    (hg.2 (toTop.map (snd X Y) z) n)).comp (realizedTensor_homotopyGroup_bijective X Y z n))
  rintro ⟨p⟩
  rfl

instance : simplicialGeometricWeakEquivalences.{u}.IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' _ simplicialGeometricWeakEquivalences_tensor

/-- The monoidal simplicial presentation of H. -/
abbrev SimplicialGeometricHomotopyCategory :=
  LocalizedMonoidal simplicialGeometricWeakEquivalences.{u}.Q
    simplicialGeometricWeakEquivalences (Iso.refl _)

/-- Localization with its strong monoidal structure. -/
abbrev toSimplicialGeometricHomotopyCategory :
    SSet.{u} ⥤ SimplicialGeometricHomotopyCategory.{u} :=
  Localization.Monoidal.toMonoidalCategory simplicialGeometricWeakEquivalences.Q
    simplicialGeometricWeakEquivalences (Iso.refl _)

/-- The H-enriched homotopy category of a simplicial category. -/
abbrev simplicialGeometricHomotopyEnrichment (C : Type v) [EnrichedCategory SSet.{u} C] :=
  TransportEnrichment toSimplicialGeometricHomotopyCategory.{u} C

variable {C : Type v} {D : Type w} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D)

/-- The H-enriched hF of a simplicial functor F, using geometric weak equivalences. -/
abbrev simplicialGeometricHomotopyFunctor :
    EnrichedFunctor SimplicialGeometricHomotopyCategory.{u}
      (simplicialGeometricHomotopyEnrichment C) (simplicialGeometricHomotopyEnrichment D) :=
  enrichedFunctorTransport toSimplicialGeometricHomotopyCategory F

theorem simplicialGeometricHomotopyFunctor_map (x y : C) :
    (simplicialGeometricHomotopyFunctor F).map x y =
      toSimplicialGeometricHomotopyCategory.map (F.map x y) :=
  enrichedFunctorTransport_map _ F x y

/-- The pairwise test in HTT Definition 1.2.10.1 is exactly full faithfulness
of the H-enriched functor. -/
theorem SimplicialFunctor.isFullyFaithful_iff_geometric :
    SimplicialFunctor.IsFullyFaithful F ↔
      EnrichedEquivalence.FullyFaithful (simplicialGeometricHomotopyFunctor F) :=
  SimplicialFunctor.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory F

end
end HigherToposTheory
