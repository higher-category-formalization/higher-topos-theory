module

public import HigherToposTheory.Chapter5.SimplicialQuillenUniverseTransport
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension

/-!
# Original replacements for a lifted simplicial Quillen pair

Choose the resolutions in the original model categories before transporting
their maps to the common universe.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories MorphismProperty SSet Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace HigherToposTheory.SplitUniverseQuillen

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{max u v}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{v, u}

local notation "N" => simplicialNerveFunctor

open DerivedQuillenAdjunction

attribute [local instance] liftedModel

variable {C D : Type (max u v)} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (ForgetEnrichment V C)] [ModelCategory (ForgetEnrichment V D)]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
  {adj : F.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)

set_option hygiene false in
local notation "F↑" => liftFunctor C F
set_option hygiene false in
local notation "G↑" => liftFunctor D G

abbrev leftValue (x : bifibrant (lifted C)) : ForgetEnrichment V D := F.forget.obj (ForgetEnrichment.of (C := C) V x.val)
abbrev rightValue (y : bifibrant (lifted D)) : ForgetEnrichment V C := G.forget.obj (ForgetEnrichment.of (C := D) V y.val)

/-- Compute the fibrant replacement in the original target model. -/
abbrev originalLeftReplacement (x : bifibrant (lifted C)) :
    leftValue (F := F) x ⟶ FibrantObject.HoCat.resolutionObj (leftValue (F := F) x) :=
  FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x)

/-- Compute the cofibrant replacement in the original source model. -/
abbrev originalRightReplacement (y : bifibrant (lifted D)) :
    CofibrantObject.HoCat.resolutionObj (rightValue (G := G) y) ⟶ rightValue (G := G) y :=
  CofibrantObject.HoCat.pResolutionObj (rightValue (G := G) y)

set_option backward.isDefEq.respectTransparency false in
include q in
theorem leftValue_isCofibrant (x : bifibrant (lifted C)) :
    IsCofibrant (leftValue (F := F) x) := by
  let : IsCofibrant (ForgetEnrichment.of (C := C) V x.val) := (isCofibrant_lift_iff (C := C) x.val).1 x.property.1
  exact quillenLeft_isCofibrant q (ForgetEnrichment.of V x.val)

set_option backward.isDefEq.respectTransparency false in
/-- The object selected by the original fibrant replacement. -/
def originalLeftObject (x : bifibrant (lifted C)) : bifibrant (lifted D) := by
  let : IsCofibrant (leftValue (F := F) x) := leftValue_isCofibrant q x
  let t := FibrantObject.HoCat.resolutionObj (leftValue (F := F) x)
  exact ⟨ForgetEnrichment.to (C := D) V t,
    (isCofibrant_lift_iff (C := D) _).2 (inferInstanceAs (IsCofibrant t)),
    (isFibrant_lift_iff (C := D) _).2 (inferInstanceAs (IsFibrant t))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The object selected by the original cofibrant replacement. -/
def originalRightObject (y : bifibrant (lifted D)) : bifibrant (lifted C) := by
  let : IsFibrant (ForgetEnrichment.of (C := D) V y.val) := (isFibrant_lift_iff (C := D) y.val).1 y.property.2
  let : IsFibrant (rightValue (G := G) y) := quillenRight_isFibrant q (ForgetEnrichment.of V y.val)
  let t := CofibrantObject.HoCat.resolutionObj (rightValue (G := G) y)
  exact ⟨ForgetEnrichment.to (C := C) V t,
    (isCofibrant_lift_iff (C := C) _).2 (inferInstanceAs (IsCofibrant t)),
    (isFibrant_lift_iff (C := C) _).2 (inferInstanceAs (IsFibrant t))⟩

/-- This is the ordinary image of the original chosen left replacement map. -/
abbrev originalLeftReplacementLifted (x : bifibrant (lifted C)) :
    (F↑).forget.obj (ForgetEnrichment.of (C := lifted C) W x.val) ⟶ ForgetEnrichment.of (C := lifted D) W (originalLeftObject q x).val :=
  (ordinaryEquiv D).functor.map (originalLeftReplacement (F := F) x)

/-- This is the ordinary image of the original chosen right replacement map. -/
abbrev originalRightReplacementLifted (y : bifibrant (lifted D)) :
    ForgetEnrichment.of (C := lifted C) W (originalRightObject q y).val ⟶ (G↑).forget.obj (ForgetEnrichment.of (C := lifted D) W y.val) :=
  (ordinaryEquiv C).functor.map (originalRightReplacement (G := G) y)

theorem originalLeftReplacementLifted_classes (x : bifibrant (lifted C)) :
    Cofibration (originalLeftReplacementLifted q x) ∧
      WeakEquivalence (originalLeftReplacementLifted q x) :=
  ⟨(cofibration_map_iff D _).2 (inferInstanceAs
      (Cofibration (FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x)))),
    (weakEquivalence_map_iff D _).2 (inferInstanceAs
      (WeakEquivalence (FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x))))⟩

theorem originalRightReplacementLifted_classes (y : bifibrant (lifted D)) :
    Fibration (originalRightReplacementLifted q y) ∧
      WeakEquivalence (originalRightReplacementLifted q y) :=
  ⟨(fibration_map_iff C _).2 (inferInstanceAs
      (Fibration (CofibrantObject.HoCat.pResolutionObj (rightValue (G := G) y)))),
    (weakEquivalence_map_iff C _).2 (inferInstanceAs
      (WeakEquivalence (CofibrantObject.HoCat.pResolutionObj (rightValue (G := G) y))))⟩

/-- The common-universe proof uses the images of the original replacement maps. -/
def originalReplacementMaps : ReplacementMaps F↑ G↑ where
  leftObj := originalLeftObject q
  rightObj := originalRightObject q
  leftReplacement := originalLeftReplacementLifted q
  rightReplacement := originalRightReplacementLifted q
  leftCofibration x := (originalLeftReplacementLifted_classes q x).1
  leftWeakEquivalence x := (originalLeftReplacementLifted_classes q x).2
  rightFibration y := (originalRightReplacementLifted_classes q y).1
  rightWeakEquivalence y := (originalRightReplacementLifted_classes q y).2

/-- The mixed point of the original fibrant replacement, in the lifted collage. -/
abbrev originalLeftPointLifted (x : bifibrant (lifted C)) :
    𝟙_ W ⟶ (source F↑ x ⟶[W] target F↑ (originalLeftObject q x)) :=
  (originalReplacementMaps q).leftPoint x

/-- The mixed point of the original cofibrant replacement, in the lifted collage. -/
abbrev originalRightPointLifted (A : EnrichedAdjunction F G) (y : bifibrant (lifted D)) :
    𝟙_ W ⟶ (source F↑ (originalRightObject q y) ⟶[W] target F↑ y) :=
  (originalReplacementMaps q).rightPoint A.lift y

theorem originalLeftPointLifted_eq (x : bifibrant (lifted C)) :
    originalLeftPointLifted q x =
      Functor.LaxMonoidal.ε L ≫ (L).map (ForgetEnrichment.homTo V (originalLeftReplacement (F := F) x)) :=
  ordinaryEquiv_homTo D _

set_option backward.isDefEq.respectTransparency false in
theorem originalRightPointLifted_eq (A : EnrichedAdjunction F G) (y : bifibrant (lifted D)) :
    originalRightPointLifted q A y =
      Functor.LaxMonoidal.ε L ≫ (L).map
        (ForgetEnrichment.homTo V (originalRightReplacement (G := G) y) ≫
          counitMate F G (originalRightObject q y).val y.val (A.counit.app y.val)) := by
  change ForgetEnrichment.homTo W ((ordinaryEquiv C).functor.map (originalRightReplacement (G := G) y)) ≫
    simplicialCounitMate F↑ G↑ (originalRightObject q y).val (d := y.val)
      (Functor.LaxMonoidal.ε L ≫ (L).map (A.counit.app y.val)) = _
  rw [ordinaryEquiv_homTo, counitMate_lift, Category.assoc, ← Functor.map_comp]

/-- The common-universe result with the transported original replacement maps. -/
def liftedAdjunction (hC : HomAxioms C) (hD : HomAxioms D) (A : EnrichedAdjunction F G) :
    QuasicategoryAdjunction ((N).obj (bifibrant (lifted C))) ((N).obj (bifibrant (lifted D))) :=
  ReplacementMaps.adjunction (liftQuillen F G q) hC.lift hD.lift
    (r := originalReplacementMaps q) A.lift

set_option backward.isDefEq.respectTransparency false in
include q in
/-- The original left replacement square has a strict representative
of its prescribed class in the original ordinary localization. -/
theorem exists_originalLeftReplacementMap {x x' : bifibrant (lifted C)}
    (f : ForgetEnrichment.of (C := C) V x.val ⟶ ForgetEnrichment.of (C := C) V x'.val) :
    let i := originalLeftReplacement (F := F) x
    let j := originalLeftReplacement (F := F) x'
    let Q := (weakEquivalences (ForgetEnrichment V D)).Q
    letI : IsIso (Q.map i) := Localization.inverts Q _ i
      (mem_weakEquivalences (FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x)))
    ∃ g : FibrantObject.HoCat.resolutionObj (leftValue (F := F) x) ⟶
        FibrantObject.HoCat.resolutionObj (leftValue (F := F) x'),
      i ≫ g = F.forget.map f ≫ j ∧
      Q.map g = inv (Q.map i) ≫ Q.map (F.forget.map f ≫ j) := by
  dsimp only
  let : IsCofibrant (leftValue (F := F) x) := leftValue_isCofibrant q x
  let : Cofibration (originalLeftReplacement (F := F) x) := inferInstanceAs
    (Cofibration (FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x)))
  let Q := (weakEquivalences (ForgetEnrichment V D)).Q
  let : IsIso (Q.map (originalLeftReplacement (F := F) x)) :=
    Localization.inverts Q _ _ (mem_weakEquivalences
      (FibrantObject.HoCat.iResolutionObj (leftValue (F := F) x)))
  exact exists_strict_extension_of_localization _ _ _ _ (IsIso.hom_inv_id_assoc _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The original right replacement square lifts through the chosen trivial
fibration, with its prescribed conjugate in the original localization. -/
theorem exists_originalRightReplacementMap {y y' : bifibrant (lifted D)}
    (f : ForgetEnrichment.of (C := D) V y.val ⟶ ForgetEnrichment.of (C := D) V y'.val) :
    let p := originalRightReplacement (G := G) y
    let p' := originalRightReplacement (G := G) y'
    let Q := (weakEquivalences (ForgetEnrichment V C)).Q
    letI : IsIso (Q.map p') := Localization.inverts Q _ p'
      (mem_weakEquivalences (CofibrantObject.HoCat.pResolutionObj (rightValue (G := G) y')))
    ∃ g : CofibrantObject.HoCat.resolutionObj (rightValue (G := G) y) ⟶
        CofibrantObject.HoCat.resolutionObj (rightValue (G := G) y'),
      g ≫ p' = p ≫ G.forget.map f ∧
      Q.map g = Q.map (p ≫ G.forget.map f) ≫ inv (Q.map p') := by
  dsimp only
  obtain ⟨g, hg⟩ := CofibrantObject.HoCat.exists_resolution_map (G.forget.map f)
  refine ⟨g, hg, ?_⟩
  let Q := (weakEquivalences (ForgetEnrichment V C)).Q
  let : IsIso (Q.map (originalRightReplacement (G := G) y')) :=
    Localization.inverts Q _ _ (mem_weakEquivalences
      (CofibrantObject.HoCat.pResolutionObj (rightValue (G := G) y')))
  apply (cancel_mono (Q.map (originalRightReplacement (G := G) y'))).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Functor.map_comp, hg]

end HigherToposTheory.SplitUniverseQuillen
