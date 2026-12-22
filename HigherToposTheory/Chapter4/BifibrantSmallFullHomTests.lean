module

public import HigherToposTheory.Chapter4.BifibrantSmallFullCones
public import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
public import HigherToposTheory.Chapter4.DiscreteHomReplacement
import all HigherToposTheory.Chapter4.BifibrantSmallFullCones
import all HigherToposTheory.Chapter4.BifibrantSmallFullCocones
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCone
import all HigherToposTheory.Chapter4.OrdinaryStrictEnrichedCocone

/-!
# Hom tests for the lifted bifibrant cones

Read the Hom cones off the whole ordinary join extensions. This identifies
both the base diagram and the actual legs, including the transports coming
from shrinking the vertex set in the proof of HTT Corollary 4.2.4.8.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MorphismProperty Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] nativeKanModel uliftEnrichment

variable {I : Type u} [SmallCategory I]
  {A : Type (u + 1)} [Category.{u} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A]

/-- In particular this applies to the two lifted cone shapes, so the image
of the vertices of the original cone is still small. -/
theorem small_vertices_of_uliftIso {K : SSet.{u}} {L : SSet.{u + 1}}
    (e : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ L) : Small.{u} (L _⦋0⦌) := by
  apply small_of_injective (f := fun x ↦ (e.inv.app (op ⦋0⦌) x).down)
  intro x y h
  have he : e.inv.app (op ⦋0⦌) x = e.inv.app (op ⦋0⦌) y := congrArg ULift.up h
  simpa only [Iso.inv_hom_id_app_apply] using congrArg (e.hom.app (op ⦋0⦌)) he

private def leftEdges (I : Type u) [SmallCategory I] : Cone (Join.inclRight (ULift.{u} (Fin 1)) I) where
  pt := Join.left (ULift.up 0)
  π :=
    { app := fun i ↦ Join.edge _ i
      naturality := fun _ j _ ↦
        Subsingleton.elim (α := (Join.left (ULift.up 0 : (ULift.{u} (Fin 1))) ⟶ Join.right j : Type u)) _ _ }

private def rightEdges (I : Type u) [SmallCategory I] : Cocone (Join.inclLeft I (ULift.{u} (Fin 1))) where
  pt := Join.right (ULift.up 0)
  ι :=
    { app := fun i ↦ Join.edge i _
      naturality := fun i _ _ ↦
        Subsingleton.elim (α := (Join.left i ⟶ Join.right (ULift.up 0 : (ULift.{u} (Fin 1))) : Type u)) _ _ }

variable {F : I ⥤ A} (h : ∀ i, IsCofibrant (F.obj i) ∧ IsFibrant (F.obj i))
  (T : Set ((modelBifibrantNerve A) _⦋0⦌)) [Small.{u} T]
  (W : BifibrantSmallFull T)

/-- The ambient bifibrant object used to test the lifted cone at `W`. -/
abbrev smallFullTestObject : BifibrantObject A :=
  (ForgetEnrichment.to SSet.{u} ((bifibrantSmallFullInclusion T).obj W)).down

private theorem inclusion_covariantHom :
    inclusion T ⋙ enrichedHomFunctor SSet.{u} _ ((inclusion T).obj W) =
      enrichedHomFunctor SSet.{u} (BifibrantSmallFull T) W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rw [Functor.comp_map, inclusion_map, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem inclusion_contravariantHom :
    (inclusion T).op ⋙ (eHomFunctor SSet.{u} _).flip.obj ((inclusion T).obj W) =
      (eHomFunctor SSet.{u} (BifibrantSmallFull T)).flip.obj W := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun X Y f ↦ ?_
  rw [Functor.comp_map, Functor.op_map, inclusion_map, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- Postcomposition in the small full subcategory recovers the ambient
postcomposition diagram and the cone on the original legs. -/
theorem bifibrantSmallFullCone_covariantHom (c : Cone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt)
    (hT : Set.range ((bifibrantConeNerve (pointwiseBifibrantCone h c hc)).app (op ⦋0⦌)) ⊆ T) :
    (⟨_, (enrichedHomFunctor SSet.{u} _ W).mapCone
      (bifibrantSmallFullCone (pointwiseBifibrantCone h c hc) T hT)⟩ : Σ G : I ⥤ SSet.{u}, Cone G) =
    ⟨_, (enrichedHomFunctor SSet.{u} A (smallFullTestObject T W).obj).mapCone c⟩ := by
  have he := congrArg (fun E ↦ E ⋙ enrichedHomFunctor SSet.{u} _ ((inclusion T).obj W))
    (smallFullCone_extension (pointwiseBifibrantCone h c hc) T hT)
  rw [Functor.assoc, inclusion_covariantHom] at he
  exact congrArg (fun E ↦ (⟨_, E.mapCone (leftEdges I)⟩ : Σ G : I ⥤ SSet.{u}, Cone G)) he

/-- Precomposition in the small full subcategory recovers the ambient
precomposition diagram and its original cone on the opposite index. -/
theorem bifibrantSmallFullCocone_contravariantHom (c : Cocone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt)
    (hT : Set.range ((bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)).app (op ⦋0⦌)) ⊆ T) :
    (⟨_, ((eHomFunctor SSet.{u} _).flip.obj W).mapCone
      (bifibrantSmallFullCocone (pointwiseBifibrantCocone h c hc) T hT).op⟩ :
        Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G) =
    ⟨_, ((eHomFunctor SSet.{u} A).flip.obj (smallFullTestObject T W).obj).mapCone c.op⟩ := by
  have he := congrArg (fun E ↦ E.op ⋙ (eHomFunctor SSet.{u} _).flip.obj ((inclusion T).obj W))
    (smallFullCocone_extension (pointwiseBifibrantCocone h c hc) T hT)
  change (ordinaryRightConeExtension (bifibrantSmallFullCocone (pointwiseBifibrantCocone h c hc) T hT)).op ⋙
    (inclusion T).op ⋙ (eHomFunctor SSet.{u} _).flip.obj ((inclusion T).obj W) = _ at he
  rw [inclusion_contravariantHom] at he
  exact congrArg (fun E ↦ (⟨_, E.mapCone (rightEdges I).op⟩ : Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G)) he

open StrictEnrichedCocone

variable [IsLocallyPresentable.{u} A] (hA : IsSimplicialModelCategory.{u} A)
  (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
  (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)

include hA hI₀ hJ₀

/-- The lifted injective cone satisfies the native Hom-presheaf criterion
of HTT 4.2.4.1, for every small full subcategory containing its vertices. -/
theorem bifibrantSmallFullCone_exhibitsHomotopyLimit [HasLimitsOfShape I A]
    (hF : IsInjectivelyFibrant F) (c : Cone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt)
    (hl : IsHomotopyLimit c)
    (hT : Set.range ((bifibrantConeNerve (pointwiseBifibrantCone h c hc)).app (op ⦋0⦌)) ⊆ T) :
    letI : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ)) :=
      hasTerminal_nativePresheaves _
    (ordinaryStrictCone (bifibrantSmallFullCone (pointwiseBifibrantCone h c hc) T hT)).ExhibitsHomotopyLimit := by
  let : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I)ᵒᵖ)) :=
    hasTerminal_nativePresheaves _
  apply (DiscreteIndex.exhibitsHomotopyLimit_iff _).2
  intro W
  let : IsFibrant c.pt := hc.2
  have he := congrArg (fun p : Σ G : I ⥤ SSet.{u}, Cone G ↦ IsHomotopyLimit p.2)
    (bifibrantSmallFullCone_covariantHom h T W c hc hT)
  exact he.mpr (isHomotopyLimit_covariantHom_of_injectiveClasses hA I₀ J₀ hI₀ hJ₀ hF c hl
    (smallFullTestObject T W).obj)

/-- The lifted projective cocone satisfies the native Hom-presheaf criterion
of HTT 4.2.4.1, using the original projective colimit comparison. -/
theorem bifibrantSmallFullCocone_exhibitsHomotopyColimit [HasColimitsOfShape I A]
    (hF : projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F))
    (c : Cocone F) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt) (hl : WeakEquivalence (colimit.desc F c))
    (hT : Set.range ((bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)).app (op ⦋0⦌)) ⊆ T) :
    letI : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I))) :=
      hasTerminal_nativePresheaves _
    (ordinaryStrictCocone (bifibrantSmallFullCocone (pointwiseBifibrantCocone h c hc) T hT)).ExhibitsHomotopyColimit := by
  let : HasTerminal (Presheaves (EnrichedCat.of SSet.{u} (DiscreteSimplicialIndex I))) :=
    hasTerminal_nativePresheaves _
  apply (DiscreteIndex.exhibitsHomotopyColimit_iff _).2
  intro W
  let : IsCofibrant c.pt := hc.1
  have he := congrArg (fun p : Σ G : Iᵒᵖ ⥤ SSet.{u}, Cone G ↦ IsHomotopyLimit p.2)
    (bifibrantSmallFullCocone_contravariantHom h T W c hc hT)
  exact he.mpr (isHomotopyLimit_contravariantHom_of_projectiveClasses hA I₀ J₀ hI₀ hJ₀ hF c hl
    (smallFullTestObject T W).obj)

end

end HigherToposTheory
