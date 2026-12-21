module

public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter2.OrdinalStraightening
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import HigherToposTheory.Chapter4.NecklaceColimit
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.OvercategoryOpposite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Coherent nerves of enriched adjunctions

[HTT Corollary 5.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=370),
April 2017, printed pp. 352–353. Both transition cylinders live in the
coherent nerve of the enriched collage of the given left adjoint.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor
local notation "Collage" => simplicialCollage
open SimplicialEnrichedCollage (source target mixedEdge)

open NativeCoherentOpposite (opHom)
local notation "SCatOp" => NativeCoherentOpposite.O

/-- The enriched mate map given by precomposition with the functor on Homs
and postcomposition with the counit. -/
@[expose] def simplicialCounitMate {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (G : D ⟶ C)
    {d : D} (c : C) (ε : 𝟙_ SSet.{u} ⟶ (F.obj (G.obj d) ⟶[SSet.{u}] d)) :
    (c ⟶[SSet.{u}] G.obj d) ⟶ (F.obj c ⟶[SSet.{u}] d) :=
  F.map c (G.obj d) ≫ enrichedHomPostcompose (F.obj c) ε

/-- An enriched adjunction in its counit formulation. The counit is natural on
the entire simplicial Homs and induces an isomorphism on each simplicial Hom
by the enriched adjunction bijection. -/
structure SimplicialEnrichedAdjunction {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) (G : D ⟶ C) where
  /-- The simplicially enriched counit. -/
  counit : GradedNatTrans (𝟙_ (Center SSet.{u})) (G ≫ F) (𝟙 D)
  /-- The original Hom adjunction, expressed by its counit mate map. -/
  isIso_mate (c : C) (d : D) : IsIso (simplicialCounitMate F G c (d := d) (counit.app d))

namespace SplitUniverseQuillen

section

variable {C D : Type v} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]

/-- The original counit mate on the original simplicial Homs. -/
@[expose] def counitMate (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D C) (c : C) (d : D) (ε : 𝟙_ SSet.{u} ⟶ F.obj (G.obj d) ⟶[SSet.{u}] d) :
    (c ⟶[SSet.{u}] G.obj d) ⟶ (F.obj c ⟶[SSet.{u}] d) :=
  F.map c (G.obj d) ≫ eHomWhiskerLeft SSet.{u} (ForgetEnrichment.of SSet.{u} (F.obj c))
    (ForgetEnrichment.homOf SSet.{u} ε)

/-- The enriched input, with the object and Hom universes independent. -/
structure EnrichedAdjunction (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D C) where
  counit : GradedNatTrans (𝟙_ (Center SSet.{u})) (G.comp SSet.{u} F) (EnrichedFunctor.id SSet.{u} D)
  isIso_mate (c : C) (d : D) : IsIso (counitMate F G c d (counit.app d))

end

set_option backward.isDefEq.respectTransparency false in
/-- Construct the adjunction from an isomorphism on the original enriched
Homs, natural in both variables. The isomorphism is oriented toward the Homs
in the target of the left adjoint. -/
def EnrichedAdjunction.ofHomIso {C D : Type v}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    {F : EnrichedFunctor SSet.{u} C D} {G : EnrichedFunctor SSet.{u} D C}
    (H : ∀ (c : C) (d : D), (c ⟶[SSet.{u}] G.obj d) ≅ (F.obj c ⟶[SSet.{u}] d))
    (naturalSource : ∀ (a b : C) (d : D),
      (F.map a b ⊗ₘ (H b d).hom) ≫ eComp SSet.{u} (F.obj a) (F.obj b) d =
        eComp SSet.{u} a b (G.obj d) ≫ (H a d).hom)
    (naturalTarget : ∀ (c : C) (a b : D),
      ((H c a).hom ▷ (a ⟶[SSet.{u}] b)) ≫ eComp SSet.{u} (F.obj c) a b =
        ((c ⟶[SSet.{u}] G.obj a) ◁ G.map a b) ≫ eComp SSet.{u} c (G.obj a) (G.obj b) ≫ (H c b).hom) :
    EnrichedAdjunction F G := by
  let ε (d : D) := eId SSet.{u} (G.obj d) ≫ (H (G.obj d) d).hom
  have mate (c : C) (d : D) : counitMate F G c d (ε d) = (H c d).hom := by
    unfold counitMate eHomWhiskerLeft
    change F.map c (G.obj d) ≫ (ρ_ _).inv ≫ _ ◁ ε d ≫ eComp SSet.{u} (F.obj c) (F.obj (G.obj d)) d = _
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro f
    have h := congrArg (fun k : ((c ⟶[SSet.{u}] G.obj d) ⊗ (G.obj d ⟶[SSet.{u}] G.obj d)) ⟶
      (F.obj c ⟶[SSet.{u}] d) ↦ k.app n (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit))
      (naturalSource c (G.obj d) d)
    have hId := congrArg (fun k : (c ⟶[SSet.{u}] G.obj d) ⟶ _ ↦ k.app n f)
      (e_comp_id SSet.{u} c (G.obj d))
    change (eComp SSet.{u} c (G.obj d) (G.obj d)).app n
      (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit) = f at hId
    change _ = (H c d).hom.app n ((eComp SSet.{u} c (G.obj d) (G.obj d)).app n
      (f, (eId SSet.{u} (G.obj d)).app n PUnit.unit)) at h
    rw [hId] at h
    exact h
  refine ⟨⟨ε, ?_⟩, fun c d ↦ ?_⟩
  · intro a b
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    have h := congrArg (fun k : ((G.obj a ⟶[SSet.{u}] G.obj a) ⊗ (a ⟶[SSet.{u}] b)) ⟶
      (F.obj (G.obj a) ⟶[SSet.{u}] b) ↦ k.app n ((eId SSet.{u} (G.obj a)).app n PUnit.unit, f))
      (naturalTarget (G.obj a) a b)
    have hId := congrArg (fun k : (G.obj a ⟶[SSet.{u}] G.obj b) ⟶ _ ↦
      k.app n ((G.map a b).app n f)) (e_id_comp SSet.{u} (G.obj a) (G.obj b))
    change (eComp SSet.{u} (G.obj a) (G.obj a) (G.obj b)).app n
      ((eId SSet.{u} (G.obj a)).app n PUnit.unit, (G.map a b).app n f) = _ at hId
    change _ = (H (G.obj a) b).hom.app n ((eComp SSet.{u} (G.obj a) (G.obj a) (G.obj b)).app n
      ((eId SSet.{u} (G.obj a)).app n PUnit.unit, (G.map a b).app n f)) at h
    rw [hId] at h
    have hm := congrArg (fun k : (G.obj a ⟶[SSet.{u}] G.obj b) ⟶ _ ↦
      k.app n ((G.map a b).app n f)) (mate (G.obj a) b)
    unfold counitMate eHomWhiskerLeft at hm
    exact hm.trans h.symm
  · rw [mate]
    infer_instance

end SplitUniverseQuillen

set_option backward.isDefEq.respectTransparency false in
/-- The two presentations give the same mate on the original simplicial Homs. -/
theorem simplicialCounitMate_eq_counitMate {C D : SmallSimplicialCategory.{u}}
    (F : C ⟶ D) (G : D ⟶ C) (c : C) (d : D)
    (ε : 𝟙_ SSet.{u} ⟶ (F.obj (G.obj d) ⟶[SSet.{u}] d)) :
    simplicialCounitMate F G c ε = SplitUniverseQuillen.counitMate F G c d ε := by
  rw [simplicialCounitMate, enrichedHomPostcompose_formula]
  unfold SplitUniverseQuillen.counitMate eHomWhiskerLeft
  exact congrArg (fun p : 𝟙_ SSet.{u} ⟶ (F.obj (G.obj d) ⟶[SSet.{u}] d) ↦
    F.map c (G.obj d) ≫ (ρ_ _).inv ≫ _ ◁ p ≫ eComp SSet.{u} (F.obj c) (F.obj (G.obj d)) d)
    (ForgetEnrichment.homTo_homOf _ _).symm

namespace SimplicialEnrichedAdjunction

set_option backward.isDefEq.respectTransparency false in
/-- Construct the adjunction from an isomorphism on the original enriched
Homs, natural in both variables. The isomorphism is oriented toward the Homs
in the target of the left adjoint. -/
def ofHomIso {C D : SmallSimplicialCategory.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (H : ∀ (c : C) (d : D), (c ⟶[SSet.{u}] G.obj d) ≅ (F.obj c ⟶[SSet.{u}] d))
    (naturalSource : ∀ (a b : C) (d : D),
      (F.map a b ⊗ₘ (H b d).hom) ≫ eComp SSet.{u} (F.obj a) (F.obj b) d =
        eComp SSet.{u} a b (G.obj d) ≫ (H a d).hom)
    (naturalTarget : ∀ (c : C) (a b : D),
      ((H c a).hom ▷ (a ⟶[SSet.{u}] b)) ≫ eComp SSet.{u} (F.obj c) a b =
        ((c ⟶[SSet.{u}] G.obj a) ◁ G.map a b) ≫ eComp SSet.{u} c (G.obj a) (G.obj b) ≫ (H c b).hom) :
    SimplicialEnrichedAdjunction F G := by
  let A := SplitUniverseQuillen.EnrichedAdjunction.ofHomIso H naturalSource naturalTarget
  refine ⟨A.counit, fun c d ↦ ?_⟩
  rw [simplicialCounitMate_eq_counitMate F G c d]
  exact A.isIso_mate c d

end SimplicialEnrichedAdjunction

section Construction

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)

/-- The inclusion of the original source as an enriched functor. -/
abbrev collageSource : C ⟶ Collage F := SimplicialEnrichedCollage.sourceInclusion F

/-- The inclusion of the original target as an enriched functor. -/
abbrev collageTarget : D ⟶ Collage F := SimplicialEnrichedCollage.targetInclusion F

private abbrev label (a : Collage F) : Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1) a

private abbrev intervalHom {x y : Fin 2} (h : x ≤ y) :
    (ULift.up.{u} x : ULift.{u} (Fin 2)) ⟶ ULift.up.{u} y :=
  homOfLE h

private local instance intervalHom_subsingleton (x y : discreteSimplicialInterval.{u})
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((x ⟶[SSet.{u}] y).obj n) :=
  inferInstanceAs (Subsingleton ((show ULift.{u} (Fin 2) from x) ⟶
    (show ULift.{u} (Fin 2) from y)))

set_option backward.isDefEq.respectTransparency false in
private def intervalFunctor {A : SmallSimplicialCategory.{u}} (l : A → Fin 2)
    (hl : ∀ {a b : A}, (a ⟶[SSet.{u}] b) _⦋0⦌ → l a ≤ l b) : A ⟶ discreteSimplicialInterval.{u} where
  obj a := ULift.up (l a)
  map a b :=
    { app := fun n ↦ ↾fun f ↦ intervalHom
        (hl ((a ⟶[SSet.{u}] b).map (SimplexCategory.const ⦋0⦌ n.unop 0).op f))
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext
        exact fun _ ↦ Subsingleton.elim _ _ }
  map_id a := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact fun _ ↦ Subsingleton.elim _ _
  map_comp a b c := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    exact fun _ ↦ Subsingleton.elim _ _

private theorem intervalFunctor_ext {A : SmallSimplicialCategory.{u}} {p q : A ⟶ discreteSimplicialInterval.{u}}
    (h : ∀ a, p.obj a = q.obj a) : p = q := by
  refine EnrichedFunctor.ext _ h fun a b ↦ ?_
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  exact fun _ ↦ Subsingleton.elim _ _

/-- The enriched collage projection which labels the source and target by the
two objects of the discretely enriched walking arrow. -/
def enrichedCollageProjection : Collage F ⟶ discreteSimplicialInterval.{u} :=
  intervalFunctor (label F) (by
    rintro (c | d) (c' | d') h
    · exact le_rfl
    · exact Fin.zero_le _
    · exact h.property.elim
    · exact le_rfl)

/-- The projection to the walking arrow of the coherent nerve of the collage. -/
abbrev coherentCollageProjection :=
  simplicialCorrespondenceProjection (enrichedCollageProjection F)

private theorem empty_kanComplex : (SimplicialEnrichedCollage.empty.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨j, hj⟩ := exists_ne i
  let x := (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    (SSet.horn.face i j hj)
  exact (f.app _ x).property.elim

private theorem collage_kan (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex) :
    ∀ x y : Collage F, (x ⟶[SSet.{u}] y).KanComplex := by
  rintro (c | d) (c' | d')
  · exact hC c c'
  · exact hD (F.obj c) d'
  · exact empty_kanComplex
  · exact hD d d'

private theorem endpoint_comp_projection {A : SmallSimplicialCategory.{u}} (s : A ⟶ Collage F)
    (i : Fin 2) (hs : ∀ a, label F (s.obj a) = i) :
    (N).map s ≫ coherentCollageProjection F = SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro x
  change (coherentCollageProjection F).app _ (((N).map s).app _ x) = _
  rw [simplicialCorrespondenceProjection_vertex, coherentNerveVertexEquiv_naturality]
  exact congrArg stdSimplex.obj₀Equiv.symm (hs _)

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_over {A : SmallSimplicialCategory.{u}}
    (k : Collage (𝟙 A) ⟶ Collage F)
    (hk : ∀ a, label F (k.obj a) = label (𝟙 A) a) :
    (coherentIdentityCollageIso A).inv ≫ (N).map k ≫ coherentCollageProjection F =
      snd _ _ := by
  have h : k ≫ enrichedCollageProjection F =
      identityCollageIntervalProjection A ≫ intervalToOrdinal.{u} := by
    apply intervalFunctor_ext
    intro a
    change ULift.up (label F (k.obj a)) = _
    rw [hk]
    change ULift.up (label (𝟙 A) a) = (thickeningToOrdinal (ULift.{u} (Fin 2))).obj _
    rw [thickeningToOrdinal_obj]
    rcases a with a | a <;> rfl
  change _ ≫ (N).map k ≫ (N).map (enrichedCollageProjection F) ≫
    discreteSimplicialIntervalNerveIso.hom = _
  rw [← (N).map_comp_assoc, h, (N).map_comp, Category.assoc]
  change (coherentIdentityCollageIso A).inv ≫
    (N).map (identityCollageIntervalProjection A) ≫ enrichedIntervalNerveIso.hom = _
  rw [← coherentIdentityCollageIso_hom_snd, Iso.inv_hom_id_assoc]

private theorem cylinderLeft_over :
    coherentCollageCylinder F ≫ coherentCollageProjection F = snd _ _ := by
  unfold coherentCollageCylinder
  rw [Category.assoc]
  exact cylinder_over F (SimplicialEnrichedCollage.identityCollageMap F) (by rintro (a | a) <;> rfl)

variable {F} {G : D ⟶ C} (A : SimplicialEnrichedAdjunction F G)

set_option backward.isDefEq.respectTransparency false in
private def rightBridgeTransform :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (G ≫ (collageSource F))
      ((𝟙 D) ≫ (collageTarget F)) where
  app d := A.counit.app d
  naturality d d' := by
    change _ ≫ ((G.map d d' ≫ 𝟙 _) ⊗ₘ A.counit.app d') ≫
        (F.map (G.obj d) (G.obj d') ▷ _) ≫ eComp SSet.{u} _ _ _ =
      (A.counit.app d ⊗ₘ (𝟙 _ ≫ 𝟙 _)) ≫ eComp SSet.{u} _ _ _
    rw [Category.comp_id, Category.comp_id, tensorHom_comp_whiskerRight_assoc]
    exact A.counit.naturality d d'

private abbrev rightCollageMap : Collage (𝟙 D) ⟶ Collage F :=
  SimplicialEnrichedCollage.desc (𝟙 D) (G ≫ (collageSource F)) (collageTarget F)
    (rightBridgeTransform A)

/-- The right transition cylinder in the same coherent collage, obtained
from the enriched counit. -/
def coherentCollageRightCylinder :
    (N).obj D ⊗ (Δ[1] : SSet.{u}) ⟶ (N).obj (Collage F) :=
  (coherentIdentityCollageIso D).inv ≫ (N).map (rightCollageMap A)

private theorem cylinderRight_over :
    coherentCollageRightCylinder A ≫ coherentCollageProjection F = snd _ _ := by
  unfold coherentCollageRightCylinder
  rw [Category.assoc]
  exact cylinder_over F (rightCollageMap A) (by rintro (a | a) <;> rfl)

set_option backward.isDefEq.respectTransparency false in
theorem coherentCollageRightCylinder_source :
    coherentCylinderEndpoint ((N).obj D) 0 ≫ coherentCollageRightCylinder A =
      (N).map G ≫ (N).map (collageSource F) := by
  rw [← coherentSourceInclusion_comp_product, coherentCollageRightCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp, ← (N).map_comp]
  exact congrArg (N).map (SimplicialEnrichedCollage.sourceInclusion_comp_desc ..)

set_option backward.isDefEq.respectTransparency false in
theorem coherentCollageRightCylinder_target :
    coherentCylinderEndpoint ((N).obj D) 1 ≫ coherentCollageRightCylinder A =
      (N).map (collageTarget F) := by
  rw [← coherentTargetInclusion_comp_product, coherentCollageRightCylinder, Category.assoc,
    Iso.hom_inv_id_assoc, ← (N).map_comp]
  exact congrArg (N).map (SimplicialEnrichedCollage.targetInclusion_comp_desc ..)

/-- The counit as an arrow from the source to the target block. -/
abbrev enrichedCollageCounitPoint (d : D) :
    𝟙_ SSet.{u} ⟶ (source F (G.obj d) ⟶[SSet.{u}] target F d) :=
  A.counit.app d

set_option backward.isDefEq.respectTransparency false in
private theorem bridge_eq_point {B E : SmallSimplicialCategory.{u}} (H : B ⟶ E) (b : B) :
    coherentCollageBridge H b = coherentNerveEdgeOfPoint (C := Collage H) (mixedEdge H b) := by
  rw [coherentNerveEdgeOfPoint_eq]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem coherentCollageRightCylinder_vertical (d : D) :
    IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv D).symm d) ≫
        coherentCollageRightCylinder A =
      (coherentNerveEdgeOfPoint (C := Collage F) (enrichedCollageCounitPoint A d)).val := by
  have h := coherentCollageCylinder_vertical (𝟙 D) d
  change IntervalCorrespondence.intervalEdge _ ≫
    ((coherentIdentityCollageIso D).inv ≫
      (N).map (collageMap (𝟙 D))) = _ at h
  have hi : collageMap (𝟙 D) = 𝟙 (Collage (𝟙 D)) := by
    refine EnrichedFunctor.ext _ (by rintro (d | d) <;> rfl) ?_
    rintro (d | d) (d' | d') <;> apply Category.comp_id
  rw [hi, (N).map_id, Category.comp_id] at h
  rw [coherentCollageRightCylinder, ← Category.assoc, h]
  change ((coherentCollageBridge (𝟙 D) d).map (rightCollageMap A)).val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_naturality, coherentNerveEdgeEquiv_coherentCollageBridge,
    coherentNerveEdgeOfPoint_eq]
  change _ = (coherentNerveEdgeEquiv (C := Collage F) (source F (G.obj d)) (target F d))
    ((coherentNerveEdgeEquiv (C := Collage F) (source F (G.obj d)) (target F d)).symm
      (SSet.unitHomEquiv _ (enrichedCollageCounitPoint A d)))
  rw [Equiv.apply_symm_apply]
  change SSet.unitHomEquiv _ (mixedEdge (𝟙 D) d ≫ (rightCollageMap A).map _ _) =
    SSet.unitHomEquiv _ (enrichedCollageCounitPoint A d)
  exact congrArg (SSet.unitHomEquiv _) (SimplicialEnrichedCollage.mixedEdge_desc ..)

set_option backward.isDefEq.respectTransparency false in
private theorem postcompose_counit (c : C) (d : D) :
    simplicialCorrespondencePostcompose (M := Collage F) (source F c) (enrichedCollageCounitPoint A d) =
      simplicialCounitMate F G c (A.counit.app d) := by
  rw [simplicialCorrespondencePostcompose_formula, simplicialCounitMate, enrichedHomPostcompose_formula]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem cartesian_counit
    (hM : ∀ x y : Collage F, (x ⟶[SSet.{u}] y).KanComplex) (d : D) :
    IsCartesianEdge (coherentCollageProjection F) (coherentNerveEdgeOfPoint (C := Collage F) (enrichedCollageCounitPoint A d)).val := by
  apply (nativeEdge_cartesian_iff (enrichedCollageProjection F) hM rfl rfl _).2
  rintro (c | d') hc
  · change HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose (M := Collage F) (source F c) _)
    rw [postcompose_counit]
    exact @hasSimplicialHomotopyInverse_of_isIso _ _ _ (A.isIso_mate c d)
  · exact ((by decide : (1 : Fin 2) ≠ 0) hc).elim

include A in
private theorem cartesian_projection
    (hM : ∀ x y : Collage F, (x ⟶[SSet.{u}] y).KanComplex) :
    IsCartesianFibration (coherentCollageProjection F) := by
  apply (isCartesianFibration_simplicialCorrespondenceProjection_iff (enrichedCollageProjection F) hM).2
  rintro (c | d) hd
  · exact (Fin.zero_ne_one hd).elim
  · refine ⟨source F (G.obj d), rfl, enrichedCollageCounitPoint A d, ?_⟩
    exact (nativeEdge_cartesian_iff (enrichedCollageProjection F) hM rfl rfl _).1
      (cartesian_counit A hM d)

end Construction

section Opposite

open NativeCoherentOpposite (stdOppositeIso stdOpposite_natural revForward opEquiv enrichedOp)
open BraidedCategory
open SimplicialEnrichedCollage (mixedEdge_precomp)

-- Reverse the thickened ordinal in each simplex, using the Book's
-- coherent realization comparison.
set_option backward.isDefEq.respectTransparency false in
private def nerveOpComparison (B : SmallSimplicialCategory.{u}) :
    ((N).obj B).op ⟶ (N).obj (SCatOp B) where
  app d := ↾fun f ↦ (stdOppositeIso d.unop).hom ≫ opHom (SSet.opObjEquiv f)
  naturality := by
    intro d e t
    apply ConcreteCategory.hom_ext
    intro f
    change revForward e.unop ≫
        enrichedOp.map (cosimplicialThickening.map (SimplexCategory.rev.map t.unop) ≫
          SSet.opObjEquiv f) =
      cosimplicialThickening.map t.unop ≫ revForward d.unop ≫
        enrichedOp.map (SSet.opObjEquiv f)
    rw [enrichedOp.map_comp, ← Category.assoc, ← stdOpposite_natural, Category.assoc,
      SimplexCategory.rev_map_rev_map]
    rfl

set_option backward.isDefEq.respectTransparency false in
private instance (B : SmallSimplicialCategory.{u}) : IsIso (nerveOpComparison B) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  apply (CategoryTheory.isIso_iff_bijective _).2
  exact ((Iso.homCongr (stdOppositeIso d.unop).symm (Iso.refl _)).bijective).comp
    ((opEquiv.fullyFaithfulFunctor.homEquiv.bijective).comp SSet.opObjEquiv.bijective)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem nerveOpComparison_naturality {B E : SmallSimplicialCategory.{u}} (p : B ⟶ E) :
    nerveOpComparison B ≫ (N).map (opHom p) = SSet.opFunctor.map ((N).map p) ≫ nerveOpComparison E := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro f
  change (_ ≫ enrichedOp.map (SSet.opObjEquiv f)) ≫ enrichedOp.map p =
    _ ≫ enrichedOp.map (SSet.opObjEquiv f ≫ p)
  rw [enrichedOp.map_comp, Category.assoc]

open RightMappingComparison (homMap)

set_option backward.isDefEq.respectTransparency false in
private theorem nerveOpComparison_point {B : SmallSimplicialCategory.{u}} {b c : B}
    (v : 𝟙_ SSet.{u} ⟶ (b ⟶[SSet.{u}] c)) :
    opEdgeMap (coherentNerveEdgeOfPoint v).val ≫ nerveOpComparison B =
      (coherentNerveEdgeOfPoint (C := SCatOp B) (b := op c) (c := op b) v).val := by
  let e := coherentNerveEdgeOfPoint v
  let k := SSet.yonedaEquiv e.val
  let q := opEdgeMap e.val ≫ nerveOpComparison B
  have hk : SSet.yonedaEquiv q = revForward ⦋1⦌ ≫ opHom k := by
    rw [show q = opEdgeMap e.val ≫ nerveOpComparison B from rfl, SSet.yonedaEquiv_comp]
    unfold opEdgeMap
    rw [yonedaEquiv_map_op]
    change revForward ⦋1⦌ ≫ opHom
      (SSet.opObjEquiv (X := (N).obj B) (SSet.opObjEquiv.symm k)) = _
    rw [Equiv.apply_symm_apply]
  have h₀ : k.obj coherentIntervalSource = b :=
    (coherentNerveEdge_source e.val).symm.trans e.property.1
  have h₁ : k.obj coherentIntervalTarget = c :=
    (coherentNerveEdge_target e.val).symm.trans e.property.2
  let e' : CoherentNerveEdge (C := SCatOp B) (op c) (op b) :=
    ⟨q, by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, hk]
      exact ⟨congrArg op h₁, congrArg op h₀⟩⟩
  change e'.val = _
  apply congrArg Subtype.val
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeEquiv_apply e', coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]
  have hh : homMap (SSet.yonedaEquiv q)
      ((coherentNerveEdge_source q).symm.trans e'.property.1)
      ((coherentNerveEdge_target q).symm.trans e'.property.2) =
      (revForward ⦋1⦌).map coherentIntervalSource coherentIntervalTarget ≫ homMap k h₀ h₁ := by
    have h₀' : (revForward ⦋1⦌ ≫ opHom k).obj coherentIntervalSource = (op c : SCatOp B) :=
      congrArg op h₁
    have h₁' : (revForward ⦋1⦌ ≫ opHom k).obj coherentIntervalTarget = (op b : SCatOp B) :=
      congrArg op h₀
    rw [homMap_congr_functor hk _ _ h₀' h₁']
    rfl
  rw [hh, ← Category.assoc]
  have hpath : coherentIntervalPathIso.hom ≫
      (revForward.{u} ⦋1⦌).map coherentIntervalSource coherentIntervalTarget =
        coherentIntervalPathIso.hom := by
    exact SimplicialEnrichedCollage.interval_hom_ext _ _
  rw [hpath]
  change SSet.unitHomEquiv (b ⟶[SSet.{u}] c) (coherentIntervalPathIso.hom ≫ homMap k h₀ h₁) =
    SSet.unitHomEquiv (b ⟶[SSet.{u}] c) v
  change SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫
    homMap (SSet.yonedaEquiv e.val) h₀ h₁) = _
  rw [← coherentNerveEdgeEquiv_apply e]
  change coherentNerveEdgeEquiv b c (coherentNerveEdgeOfPoint v) = _
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply]

private def flipInterval : SCatOp discreteSimplicialInterval.{u} ⟶ discreteSimplicialInterval.{u} :=
  intervalFunctor (fun x ↦ (discreteSimplicialIntervalEndpoint x.unop).rev)
    (fun {x y} h ↦ Fin.rev_le_rev.mpr
      (@leOfHom (ULift.{u} (Fin 2)) _ y.unop x.unop h))

set_option backward.isDefEq.respectTransparency false in
private instance : IsIso flipInterval.{u} := by
  let h : ∀ x y : SCatOp discreteSimplicialInterval.{u}, IsIso (flipInterval.map x y) := by
    intro x y
    let a := discreteSimplicialIntervalEndpoint y.unop
    let b := discreteSimplicialIntervalEndpoint x.unop
    by_cases hab : a ≤ b
    · exact isIso_of_isTerminal (discreteOrdinalHomTerminal (J := ULift.{u} (Fin 2)) hab)
        (discreteOrdinalHomTerminal (J := ULift.{u} (Fin 2)) (Fin.rev_le_rev.mpr hab)) _
    · exact isIso_of_isInitial (discreteOrdinalHomInitial (J := ULift.{u} (Fin 2)) (lt_of_not_ge hab))
        (discreteOrdinalHomInitial (J := ULift.{u} (Fin 2)) (Fin.rev_lt_rev.mpr (lt_of_not_ge hab))) _
  let := h
  apply isIso_of_bijective_obj flipInterval
  constructor
  · intro a b hab
    apply Opposite.unop_injective
    apply discreteSimplicialIntervalObjectEquiv.injective
    exact Fin.rev_injective (congrArg discreteSimplicialIntervalEndpoint hab)
  · intro a
    exact ⟨op (ULift.up (discreteSimplicialIntervalEndpoint a).rev), ULift.ext (Fin.rev_rev _)⟩

private abbrev oppositeProjection {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D) :
    SCatOp (Collage F) ⟶ discreteSimplicialInterval.{u} :=
  opHom (enrichedCollageProjection F) ≫ flipInterval

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesian_mixedEdge {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hM : ∀ x y : Collage F, (x ⟶[SSet.{u}] y).KanComplex) (c : C) :
    IsCocartesianEdge (coherentCollageProjection F) (coherentCollageBridge F c).val := by
  let M := Collage F
  let q := oppositeProjection F
  let m := mixedEdge F c
  let e := (coherentNerveEdgeOfPoint (C := M) m).val
  let e' := (coherentNerveEdgeOfPoint (C := SCatOp M) (b := op (target F (F.obj c)))
    (c := op (source F c)) m).val
  have hcart : IsCartesianEdge (simplicialCorrespondenceProjection q) e' := by
    apply (nativeEdge_cartesian_iff q (fun x y ↦ hM y.unop x.unop)
      (b := op (target F (F.obj c))) (c := op (source F c)) rfl rfl m).2
    intro a ha
    rcases a with ⟨a⟩
    rcases a with a | d
    · exact ((by decide : (1 : Fin 2) ≠ 0) ha).elim
    · have h := mixedEdge_precomp F c d
      have he : simplicialCorrespondencePostcompose (M := SCatOp M) (op (target F d)) m =
          𝟙 (F.obj c ⟶[SSet.{u}] d) := by
        rw [simplicialCorrespondencePostcompose_formula]
        apply NatTrans.ext
        funext n
        apply ConcreteCategory.hom_ext
        intro x
        exact congrArg (fun k : (F.obj c ⟶[SSet.{u}] d) ⟶ _ ↦ k.app n x) h
      change HasSimplicialHomotopyInverse (simplicialCorrespondencePostcompose (M := SCatOp M) (op (target F d)) m)
      rw [he]
      exact hasSimplicialHomotopyInverse_of_isIso (𝟙 (F.obj c ⟶[SSet.{u}] d))
  let i := nerveOpComparison M
  let j := SSet.opFunctor.map discreteSimplicialIntervalNerveIso.inv ≫
    nerveOpComparison discreteSimplicialInterval.{u} ≫ (N).map flipInterval.{u} ≫
      discreteSimplicialIntervalNerveIso.hom
  have hj : IsIso j := by dsimp [j]; infer_instance
  have comm : i ≫ simplicialCorrespondenceProjection q = SSet.opFunctor.map (coherentCollageProjection F) ≫ j := by
    dsimp only [i, q, oppositeProjection, j, coherentCollageProjection, simplicialCorrespondenceProjection]
    simp only [(N).map_comp, Category.assoc, SSet.opFunctor.map_comp, ← SSet.opFunctor.map_comp_assoc,
      Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp, ← nerveOpComparison_naturality_assoc]
    rfl
  have hend : opEdgeMap e ≫ i = e' := nerveOpComparison_point (B := M) (b := source F c) (c := target F (F.obj c)) m
  have hp : IsCartesianEdge (SSet.opFunctor.map (coherentCollageProjection F)) (opEdgeMap e) :=
    isCartesianEdge_of_isPullback (IsPullback.of_horiz_isIso ⟨comm⟩) _ (hend.symm ▸ hcart)
  rw [bridge_eq_point, isCocartesianEdge_iff_shared]
  exact (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op _ _).2
    ((isCartesianEdge_iff_shared _ _).1 hp)

end Opposite

section StrictFibers

open RightMappingComparison (homMap)

private theorem homMap_ident {T M : SmallSimplicialCategory.{u}} (k : T ⟶ M)
    {x : T} {a : M} (h : k.obj x = a) :
    eId SSet.{u} x ≫ homMap k h h = eId SSet.{u} a := by
  subst a
  simp [homMap]

private theorem homMap_composition {T M : SmallSimplicialCategory.{u}} (k : T ⟶ M)
    {x y z : T} {a b c : M} (hx : k.obj x = a) (hy : k.obj y = b) (hz : k.obj z = c) :
    eComp SSet.{u} x y z ≫ homMap k hx hz =
      (homMap k hx hy ⊗ₘ homMap k hy hz) ≫ eComp SSet.{u} a b c := by
  subst a b c
  simp [homMap]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lift_enriched {T A M : SmallSimplicialCategory.{u}} (j : A ⟶ M)
    (hj : ∀ a b : A, IsIso (j.map a b)) (k : T ⟶ M)
    (a : T → A) (ha : ∀ x, k.obj x = j.obj (a x)) :
    ∃ l : T ⟶ A, l ≫ j = k := by
  let := hj
  let l : T ⟶ A :=
    { obj := a
      map x y := homMap k (ha x) (ha y) ≫ inv (j.map (a x) (a y))
      map_id x := by
        apply (cancel_mono (j.map (a x) (a x))).1
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, homMap_ident, j.map_id]
      map_comp x y z := by
        apply (cancel_mono (j.map (a x) (a z))).1
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, j.map_comp]
        rw [homMap_composition k (ha x) (ha y) (ha z), ← Category.assoc, tensorHom_comp_tensorHom]
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] }
  refine ⟨l, EnrichedFunctor.ext _ (fun x ↦ (ha x).symm) ?_⟩
  intro x y
  change (homMap k (ha x) (ha y) ≫ inv (j.map (a x) (a y)) ≫ j.map (a x) (a y)) ≫
    eqToHom _ = k.map x y
  simp [homMap, eqToHom_trans]

-- A simplex belongs to the actual endpoint fiber exactly when every
-- object in its thickened ordinal lands in the specified full block.
set_option backward.isDefEq.respectTransparency false in
private theorem strict_endpoint_isIso {A M : SmallSimplicialCategory.{u}}
    (p : M ⟶ discreteSimplicialInterval.{u}) (j : A ⟶ M) (i : Fin 2)
    (h : (N).map j ≫ simplicialCorrespondenceProjection p = SSet.const (stdSimplex.obj₀Equiv.symm i))
    (hj : ∀ a b : A, IsIso (j.map a b)) (hinj : Function.Injective j.obj)
    (hsurj : ∀ m : M, discreteSimplicialIntervalEndpoint (p.obj m) = i → ∃ a : A, m = j.obj a) :
    IsIso (pullback.lift ((N).map j) (stdSimplex.isTerminalObj₀.from _) (by rw [h, SSet.comp_const])) := by
  let v : SSet.{u} := correspondenceFiber (simplicialCorrespondenceProjection p) i
  let J : (N).obj A ⟶ v :=
    pullback.lift ((N).map j) (stdSimplex.isTerminalObj₀.from _) (by rw [h, SSet.comp_const])
  change IsIso J
  let : Mono j := mono_of_enrichedFullyFaithful_obj_injective j hj hinj
  let : PreservesLimits N := coherentRealizationAdjunction.rightAdjoint_preservesLimits
  let : Mono ((N).map j) := inferInstance
  have : Mono J := mono_of_mono_fac (pullback.lift_fst _ _ _)
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  apply (CategoryTheory.isIso_iff_bijective _).2
  refine ⟨(mono_iff_injective _).1 (inferInstance : Mono (J.app n)), ?_⟩
  intro w
  let t : (stdSimplex.{u}).obj n.unop ⟶ v := SSet.yonedaEquiv.symm w
  let k : cosimplicialThickening.{u}.obj n.unop ⟶ M :=
    SSet.yonedaEquiv (t ≫ pullback.fst _ _)
  have hobj (x : cosimplicialThickening.{u}.obj n.unop) :
      ∃ a : A, k.obj x = j.obj a := by
    let b := SimplexCategory.const ⦋0⦌ n.unop x.as.down
    let y := SSet.yonedaEquiv (stdSimplex.map b ≫ t ≫ pullback.fst _ _)
    have hy : coherentNerveVertexEquiv M y = k.obj x := by
      change coherentNerveVertexEquiv M
        (SSet.yonedaEquiv (stdSimplex.map b ≫ (t ≫ pullback.fst _ _))) = _
      rw [← SSet.yonedaEquiv_naturality, coherentNerveVertexEquiv_eval]
      rfl
    have ht : (stdSimplex.map b ≫ t ≫ pullback.fst _ _) ≫ simplicialCorrespondenceProjection p =
        SSet.const (stdSimplex.obj₀Equiv.symm i) := by
      simp only [Category.assoc, pullback.condition, SSet.comp_const]
    have hm := congrArg SSet.yonedaEquiv ht
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, simplicialCorrespondenceProjection_vertex] at hm
    change stdSimplex.obj₀Equiv.symm
      (discreteSimplicialIntervalEndpoint (p.obj (coherentNerveVertexEquiv M y))) = _ at hm
    rw [hy] at hm
    exact hsurj _ (stdSimplex.obj₀Equiv.symm.injective hm)
  choose a ha using hobj
  obtain ⟨l, hl⟩ := exists_lift_enriched j hj k a ha
  have hJ : SSet.yonedaEquiv.symm l ≫ J = t := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨l, ?_⟩
  have he := congrArg (SSet.yonedaEquiv (X := v)) hJ
  simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, t] using he

variable {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)

private abbrev endpointInclusion {A : SmallSimplicialCategory.{u}}
    (s : A ⟶ Collage F) (i : Fin 2) (hs : ∀ a, label F (s.obj a) = i) :
    (N).obj A ⟶ correspondenceFiber (coherentCollageProjection F) i :=
  pullback.lift ((N).map s) (stdSimplex.isTerminalObj₀.from _)
    ((endpoint_comp_projection F s i hs).trans (SSet.comp_const _ _).symm)

private theorem sourceInclusion_isIso :
    IsIso (endpointInclusion F (collageSource F) 0 (fun _ ↦ rfl)) :=
  strict_endpoint_isIso (enrichedCollageProjection F) (collageSource F) 0
    (endpoint_comp_projection F (collageSource F) 0 (fun _ ↦ rfl))
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) Sum.inl_injective (by
      rintro (c | d) hd
      · exact ⟨c, rfl⟩
      · exact ((by decide : (1 : Fin 2) ≠ 0) hd).elim)

private theorem targetInclusion_isIso :
    IsIso (endpointInclusion F (collageTarget F) 1 (fun _ ↦ rfl)) :=
  strict_endpoint_isIso (enrichedCollageProjection F) (collageTarget F) 1
    (endpoint_comp_projection F (collageTarget F) 1 (fun _ ↦ rfl))
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) Sum.inr_injective (by
      rintro (c | d) hd
      · exact (Fin.zero_ne_one hd).elim
      · exact ⟨d, rfl⟩)

/-- The source inclusion into the strict zero fiber. -/
def coherentCollageSourceFiberMap : (N).obj C ⟶ correspondenceFiber (coherentCollageProjection F) 0 :=
  endpointInclusion F (collageSource F) 0 (fun _ ↦ rfl)

/-- The target inclusion into the strict one fiber. -/
def coherentCollageTargetFiberMap : (N).obj D ⟶ correspondenceFiber (coherentCollageProjection F) 1 :=
  endpointInclusion F (collageTarget F) 1 (fun _ ↦ rfl)

/-- The interval correspondence with the strict endpoint fibers of the
coherent collage. Its two specified endpoint maps are isomorphisms. -/
@[expose] def coherentCollageCorrespondence : IntervalCorrespondence ((N).obj C) ((N).obj D) where
  total := (N).obj (Collage F)
  projection := coherentCollageProjection F
  source := coherentCollageSourceFiberMap F
  target := coherentCollageTargetFiberMap F
  sourceEquivalence := by
    let : IsIso (coherentCollageSourceFiberMap F) := sourceInclusion_isIso F
    exact SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := by
    let : IsIso (coherentCollageTargetFiberMap F) := targetInclusion_isIso F
    exact SSet.categoricalEquivalences.of_isIso _

instance : IsIso (coherentCollageCorrespondence F).source := sourceInclusion_isIso F

instance : IsIso (coherentCollageCorrespondence F).target := targetInclusion_isIso F

/-- The source inclusion into the total simplicial set is the original nerve inclusion. -/
@[simp]
theorem coherentCollageCorrespondence_sourceInclusion :
    (coherentCollageCorrespondence F).sourceInclusion = (N).map (collageSource F) :=
  pullback.lift_fst _ _ _

/-- The target inclusion into the total simplicial set is the original nerve inclusion. -/
@[simp]
theorem coherentCollageCorrespondence_targetInclusion :
    (coherentCollageCorrespondence F).targetInclusion = (N).map (collageTarget F) :=
  pullback.lift_fst _ _ _

end StrictFibers

section Adjunction

variable {C D : SmallSimplicialCategory.{u}} {F : C ⟶ D} {G : D ⟶ C}
  (A : SimplicialEnrichedAdjunction F G)
  (hC : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
  (hD : ∀ x y : D, (x ⟶[SSet.{u}] y).KanComplex)

include hC hD in
/-- The original left nerve map is associated to the coherent collage,
with the cylinder of the enriched left adjoint. -/
theorem coherentCollage_isAssociatedLeft (F : C ⟶ D) :
    (coherentCollageCorrespondence F).IsAssociatedLeft ((N).map F) := by
  refine ⟨⟨coherentCollageCylinder F, cylinderLeft_over F, ?_, ?_⟩, ?_⟩
  · rw [coherentCollageCorrespondence_sourceInclusion]
    exact coherentCollageCylinder_source F
  · rw [coherentCollageCorrespondence_targetInclusion]
    exact coherentCollageCylinder_target F
  · intro x
    obtain ⟨c, rfl⟩ := (coherentNerveVertexEquiv C).symm.surjective x
    change IsCocartesianEdge (coherentCollageProjection F)
      (IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv C).symm c) ≫ coherentCollageCylinder F)
    rw [coherentCollageCylinder_vertical]
    exact cocartesian_mixedEdge F (collage_kan F hC hD) c

include A hC hD in
/-- The original right nerve map is associated to that same collage,
with the cylinder of the enriched counit. -/
theorem coherentCollage_isAssociatedRight :
    (coherentCollageCorrespondence F).IsAssociatedRight ((N).map G) := by
  refine ⟨⟨coherentCollageRightCylinder A, cylinderRight_over A, ?_, ?_⟩, ?_⟩
  · rw [coherentCollageCorrespondence_sourceInclusion]
    exact coherentCollageRightCylinder_source A
  · rw [coherentCollageCorrespondence_targetInclusion]
    exact coherentCollageRightCylinder_target A
  · intro y
    obtain ⟨d, rfl⟩ := (coherentNerveVertexEquiv D).symm.surjective y
    change IsCartesianEdge (coherentCollageProjection F)
      (IntervalCorrespondence.intervalEdge ((coherentNerveVertexEquiv D).symm d) ≫
        coherentCollageRightCylinder A)
    rw [coherentCollageRightCylinder_vertical]
    exact cartesian_counit A (collage_kan F hC hD) d

private theorem nerve_quasicategory_of_locallyKan (B : SmallSimplicialCategory.{u})
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex) : ((N).obj B).Quasicategory :=
  @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u} B) _ _
    (fun x y ↦ hB (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y))

/-- The coherent collage is the Cartesian and coCartesian correspondence
of the original enriched adjunction. -/
@[expose] def coherentNerveAdjunction : QuasicategoryAdjunction ((N).obj C) ((N).obj D) where
  toIntervalCorrespondence := coherentCollageCorrespondence F
  sourceQuasicategory := by exact nerve_quasicategory_of_locallyKan C hC
  targetQuasicategory := by exact nerve_quasicategory_of_locallyKan D hD
  cartesian := by exact cartesian_projection A (collage_kan F hC hD)
  cocartesian := by
    let : InnerFibration (coherentCollageCorrespondence F).projection :=
      simplicialCorrespondenceProjection_innerFibration (enrichedCollageProjection F) (collage_kan F hC hD)
    exact (coherentCollageCorrespondence F).isCocartesianFibration_of_associatedLeft
      (coherentCollage_isAssociatedLeft hC hD F)

include A hC hD in
/-- HTT Corollary 5.2.4.5. The actual coherent nerve maps of an enriched
adjunction between locally Kan simplicial categories are adjoint. -/
theorem isQuasicategoryLeftAdjoint_coherentNerve :
    IsQuasicategoryLeftAdjoint ((N).map F) ((N).map G) :=
  ⟨coherentNerveAdjunction A hC hD, coherentCollage_isAssociatedLeft hC hD F,
    coherentCollage_isAssociatedRight A hC hD⟩

end Adjunction

end

end HigherToposTheory
