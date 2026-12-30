module

public import HigherToposTheory.Chapter7.DerivedHypercoverColimit
import all HigherToposTheory.Chapter7.DerivedHypercoverColimit
public import HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison
import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence
import HigherToposTheory.Chapter5.StrictDiagramEvaluation

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory
open DerivedHypercoverColimit HypercoverExInfinity CoherentHypercoverIndex HypercoverIndex
open LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence

universe u v w z

noncomputable section

attribute [local instance] diagramSimplicialEnrichment prodEnrichment
attribute [local instance 4000] StrictDiagram.kanEnriched

section Evaluation

variable {A : Type v} [EnrichedCategory SSet.{u} A]
  {B : Type w} [EnrichedCategory SSet.{u} B]
  {T : Type z} [EnrichedCategory SSet.{u} T]

private def mergeMaps {M P Q : SSet.{u}}
    (f : M ⟶ exInfinity.obj P) (g : M ⟶ exInfinity.obj Q) :
    M ⟶ exInfinity.obj (P ⨯ Q) :=
  prod.lift f g ≫ inv (prodComparison exInfinity P Q)

@[reassoc] private theorem mergeMaps_fst {M P Q : SSet.{u}}
    (f : M ⟶ exInfinity.obj P) (g : M ⟶ exInfinity.obj Q) :
    mergeMaps f g ≫ exInfinity.map prod.fst = f := by
  rw [← prodComparison_fst, mergeMaps, Category.assoc, IsIso.inv_hom_id_assoc,
    prod.lift_fst]

@[reassoc] private theorem mergeMaps_snd {M P Q : SSet.{u}}
    (f : M ⟶ exInfinity.obj P) (g : M ⟶ exInfinity.obj Q) :
    mergeMaps f g ≫ exInfinity.map prod.snd = g := by
  rw [← prodComparison_snd, mergeMaps, Category.assoc, IsIso.inv_hom_id_assoc,
    prod.lift_snd]

set_option backward.isDefEq.respectTransparency false in
/-- Pair completed hom simplices before applying a transported enriched evaluation. -/
private def pairCompleted (F : EnrichedFunctor SSet.{u} T (Completed.{u} A))
    (G : EnrichedFunctor SSet.{u} T (Completed.{u} B)) :
    EnrichedFunctor SSet.{u} T (Completed.{u} (EnrichedProd A B)) := by
  let a (x : T) : A := F.obj x
  let b (x : T) : B := G.obj x
  let f (x y : T) : (x ⟶[SSet.{u}] y) ⟶ exInfinity.obj (a x ⟶[SSet.{u}] a y) := F.map x y
  let g (x y : T) : (x ⟶[SSet.{u}] y) ⟶ exInfinity.obj (b x ⟶[SSet.{u}] b y) := G.map x y
  refine
    { obj := fun x ↦ ((a x, b x) : EnrichedProd A B)
      map := fun x y ↦ mergeMaps (f x y) (g x y)
      map_id := ?_
      map_comp := ?_ }
  · intro x
    apply (cancel_mono (prodComparison exInfinity (a x ⟶[SSet.{u}] a x)
      (b x ⟶[SSet.{u}] b x))).mp
    apply prod.hom_ext
    · change (eId SSet.{u} x ≫ mergeMaps (f x x) (g x x)) ≫
          prodComparison exInfinity _ _ ≫ prod.fst =
        (Functor.LaxMonoidal.ε exInfinity ≫
          exInfinity.map (prodId (V := SSet.{u}) (a x, b x))) ≫
          prodComparison exInfinity _ _ ≫ prod.fst
      rw [prodComparison_fst, Category.assoc, mergeMaps_fst, Category.assoc,
        ← Functor.map_comp, prod.lift_fst]
      exact F.map_id x
    · change (eId SSet.{u} x ≫ mergeMaps (f x x) (g x x)) ≫
          prodComparison exInfinity _ _ ≫ prod.snd =
        (Functor.LaxMonoidal.ε exInfinity ≫
          exInfinity.map (prodId (V := SSet.{u}) (a x, b x))) ≫
          prodComparison exInfinity _ _ ≫ prod.snd
      rw [prodComparison_snd, Category.assoc, mergeMaps_snd, Category.assoc,
        ← Functor.map_comp, prod.lift_snd]
      exact G.map_id x
  · intro x y z
    let p := (a x, b x)
    let q := (a y, b y)
    let r := (a z, b z)
    apply (cancel_mono (prodComparison exInfinity (a x ⟶[SSet.{u}] a z)
      (b x ⟶[SSet.{u}] b z))).mp
    apply prod.hom_ext
    · change (eComp SSet.{u} x y z ≫ mergeMaps (f x z) (g x z)) ≫
          prodComparison exInfinity _ _ ≫ prod.fst =
        ((mergeMaps (f x y) (g x y) ⊗ₘ mergeMaps (f y z) (g y z)) ≫
          Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (prodComp (V := SSet.{u}) p q r)) ≫
          prodComparison exInfinity _ _ ≫ prod.fst
      rw [prodComparison_fst, Category.assoc, mergeMaps_fst]
      simp only [Category.assoc]
      rw [← exInfinity.map_comp, prodComp_fst, exInfinity.map_comp]
      rw [← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
        mergeMaps_fst, mergeMaps_fst]
      exact F.map_comp x y z
    · change (eComp SSet.{u} x y z ≫ mergeMaps (f x z) (g x z)) ≫
          prodComparison exInfinity _ _ ≫ prod.snd =
        ((mergeMaps (f x y) (g x y) ⊗ₘ mergeMaps (f y z) (g y z)) ≫
          Functor.LaxMonoidal.μ exInfinity _ _ ≫ exInfinity.map (prodComp (V := SSet.{u}) p q r)) ≫
          prodComparison exInfinity _ _ ≫ prod.snd
      rw [prodComparison_snd, Category.assoc, mergeMaps_snd]
      simp only [Category.assoc]
      rw [← exInfinity.map_comp, prodComp_snd, exInfinity.map_comp]
      rw [← Functor.LaxMonoidal.μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
        mergeMaps_snd, mergeMaps_snd]
      exact G.map_comp x y z

end Evaluation

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

local notation "H" => ObjectClass.split J X

private abbrev AllStrict (C : Type u) [SmallCategory C] :=
  (⊤ : ObjectProperty (EnrichedFunctorCategory SSet.{u} (presheafIndex C) SSet.{u})).FullSubcategory

private abbrev EvaluationInput (C : Type u) [SmallCategory C] :=
  EnrichedProd (AllStrict C) (presheafIndex C)

private def strictDiagramProjection :
    EnrichedFunctor SSet.{u} (Index H) (AllStrict C) :=
  let F := (forgetAugmentation (A := H)).comp SSet.{u} (presheafToStrict C)
  { obj a := ⟨F.obj a, trivial⟩
    map := F.map
    map_id := F.map_id
    map_comp := F.map_comp }

private def siteProjection :
    EnrichedFunctor SSet.{u} (EvaluationInput C) (presheafIndex C) where
  obj p := p.2
  map _ _ := prod.snd
  map_id _ := prod.lift_snd _ _
  map_comp p q r := prodComp_snd p q r

private def strictEvaluation :
    EnrichedFunctor SSet.{u} (EvaluationInput C) SSet.{u} :=
  let F := evaluate (presheafIndex C) ⊤ ⊤ (fun _ _ ↦ trivial)
    (prodFst SSet.{u} (AllStrict C) (presheafIndex C)) siteProjection
  { obj a := (F.obj a).obj
    map := F.map
    map_id := F.map_id
    map_comp := F.map_comp }

private def completedEvaluation {T : Type z} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (KanIndex H))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) : EnrichedFunctor SSet.{u} T KanCat.{u} :=
  (pairCompleted (α.comp _ (enrichedFunctorTransport exInfinity strictDiagramProjection))
    (β.comp _ HypercoverExInfinity.unit)).comp _
    ((enrichedFunctorTransport exInfinity (strictEvaluation (C := C))).comp _ kanCompletion)

set_option backward.isDefEq.respectTransparency false in
private theorem completedEvaluation_precomp {T U : Type z} [EnrichedCategory SSet.{u} T]
    [EnrichedCategory SSet.{u} U] (θ : EnrichedFunctor SSet.{u} U T)
    (α : EnrichedFunctor SSet.{u} T (KanIndex H)) (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    completedEvaluation (θ.comp _ α) (θ.comp _ β) =
      θ.comp _ (completedEvaluation α β) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [completedEvaluation, EnrichedFunctor.comp, pairCompleted, mergeMaps, eqToHom_refl,
    Category.comp_id, Category.assoc]
  rw [← prod.comp_lift, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of an original completed refinement family at a simplex of the site.
Its values are the objectwise Ex∞ of the original presheaves. -/
public def completedProjectionEvaluation :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ) ⊗ SimplicialNerve (KanIndex H) ⟶
      spaces.{u} where
  app n := ↾fun p ↦ completedEvaluation p.2
    ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n p.1.down)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨β, α⟩
    let τ := SimplicialThickening.functor θ.unop.toOrderHom.uliftMap
    change completedEvaluation (τ.comp _ α)
        ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app m ((nerve Cᵒᵖ).map θ β.down)) =
      τ.comp _ (completedEvaluation α ((nerveToDiscreteSimplicialNerve Cᵒᵖ).app n β.down))
    rw [← completedEvaluation_precomp]
    congr 1

/-- The evaluation of any completed simplex uses its original presheaf at each site object. -/
theorem completedEvaluation_obj {T : Type z} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (KanIndex H))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) (x : T) :
    ((completedEvaluation α β).obj x).obj =
      exInfinity.obj ((show Index H from α.obj x).obj.left.obj (show Cᵒᵖ from β.obj x)) :=
  rfl

/-- The coherent projection of the actual completed hypercovers into the Book's presheaves. -/
public def completedPresheafProjection : SimplicialNerve (KanIndex H) ⟶ presheaves (nerve C) :=
  MonoidalClosed.curry completedProjectionEvaluation ≫
    (pre ((SSet.uliftFunctor.{u + 1, u}).map (nerveOpIso C).inv)).app spaces.{u}

end

end HigherToposTheory.HoyoisTestSpaceNaturality
