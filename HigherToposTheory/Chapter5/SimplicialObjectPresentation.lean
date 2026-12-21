module

public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
public import Mathlib.CategoryTheory.Category.ULift

/-!
# Object presentations of simplicially enriched model categories

Relabeling the objects by `ULift` leaves the simplicial Homs and all three
model classes in their original universes. The nerve comparison is degreewise
postcomposition on the actual ordinal simplices.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

universe u v w a b

namespace HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}

/-- A change of object universe that keeps the original enriched Homs. -/
def Objects.{p, q} (C : Type q) : Type (max p q) := ULift.{p} C

instance (C : Type v) [EnrichedCategory V C] : EnrichedCategory V (Objects.{a} C) where
  Hom x y := x.down ⟶[V] y.down
  id x := eId V x.down
  comp x y z := eComp V x.down y.down z.down
  id_comp x y := e_id_comp V x.down y.down
  comp_id x y := e_comp_id V x.down y.down
  assoc w x y z := e_assoc V w.down x.down y.down z.down

variable {C : Type v} {D : Type w} [EnrichedCategory V C] [EnrichedCategory V D]

/-- The object lift of an enriched functor has its original Hom maps. -/
def map (F : EnrichedFunctor V C D) :
    EnrichedFunctor V (Objects.{a} C) (Objects.{b} D) where
  obj x := ⟨F.obj x.down⟩
  map x y := F.map x.down y.down
  map_id x := F.map_id x.down
  map_comp x y z := F.map_comp x.down y.down z.down

/-- The enriched inclusion into the lifted object presentation. -/
def up (C : Type v) [EnrichedCategory V C] : EnrichedFunctor V C (Objects.{a} C) where
  obj := ULift.up
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    rfl

/-- The enriched projection to the original objects. -/
def down (C : Type v) [EnrichedCategory V C] : EnrichedFunctor V (Objects.{a} C) C where
  obj := ULift.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.id_comp, Category.comp_id, id_tensorHom_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The enrichment-forgetting category of the presented model is an object-only lift. -/
def ordinary (C : Type v) [EnrichedCategory V C] :
    ForgetEnrichment V C ≌ ForgetEnrichment V (Objects.{a} C) :=
  CategoryTheory.ULift.equivalence

/-- The original counit mate for source and target in separate object universes. -/
def mate (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) (c : C) (d : D)
    (ε : 𝟙_ V ⟶ F.obj (G.obj d) ⟶[V] d) :
    (c ⟶[V] G.obj d) ⟶ (F.obj c ⟶[V] d) :=
  F.map c (G.obj d) ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj c))
    (ForgetEnrichment.homOf V ε)

/-- The original enriched adjunction with independent source and target object universes. -/
structure Adjunction (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  counit : GradedNatTrans (𝟙_ (Center V)) (G.comp V F) (EnrichedFunctor.id V D)
  isIso_mate (c : C) (d : D) : IsIso (mate F G c d (counit.app d))

set_option backward.isDefEq.respectTransparency false in
/-- Relabeling preserves the original counit and its mate. -/
def Adjunction.present {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (A : Adjunction F G) :
    EnrichedAdjunction (map.{u, v, w, max v w a, max v w a} F)
      (map.{u, w, v, max v w a, max v w a} G) where
  counit := ⟨fun y ↦ A.counit.app y.down, fun x y ↦ A.counit.naturality x.down y.down⟩
  isIso_mate c d := A.isIso_mate c.down d.down

/-- The presented mate is the actual mate, as a map in the original Hom universe. -/
theorem mate_present {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (A : Adjunction F G) (c : Objects.{max v w a} C) (d : Objects.{max v w a} D) :
    counitMate (map F) (map G) c d ((Adjunction.present.{u, v, w, a} A).counit.app d) =
      mate F G c.down d.down (A.counit.app d.down) := rfl

/-- The actual nerve of the original enriched category. -/
abbrev nerve (C : Type v) [EnrichedCategory V C] : SSet.{max u v} :=
  SimplicialNerve (ForgetEnrichment V C)

/-- Postcomposition on simplices, with source and target in a common simplicial-set universe. -/
def nerveMap (F : EnrichedFunctor V C D) :
    (SSet.uliftFunctor.{max w a, max u v}).obj (nerve C) ⟶
      (SSet.uliftFunctor.{max v a, max u w}).obj (nerve D) where
  app _ := ↾fun s ↦ ULift.up (s.down.comp V F)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- An object bijection with inverse enriched functors induces an isomorphism of the
actual nerves after placing their simplices in a common universe. -/
def nerveIso (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C)
    (hFG : F.comp V G = EnrichedFunctor.id V C)
    (hGF : G.comp V F = EnrichedFunctor.id V D) :
    (SSet.uliftFunctor.{max w a, max u v}).obj (nerve C) ≅
      (SSet.uliftFunctor.{max v a, max u w}).obj (nerve D) where
  hom := nerveMap.{u, v, w, a} F
  inv := nerveMap.{u, w, v, a} G
  hom_inv_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    change ULift.up ((s.down.comp V F).comp V G) = s
    rw [HigherToposTheory.EnrichedFunctor.comp_assoc, hFG]
    congr 1
  inv_hom_id := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro s
    change ULift.up ((s.down.comp V G).comp V F) = s
    rw [HigherToposTheory.EnrichedFunctor.comp_assoc, hGF]
    congr 1

/-- Removing a degreewise `ULift` within the same universe. -/
def simplifyNerveLift (X : SSet.{a}) : (SSet.uliftFunctor.{a, a}).obj X ≅ X :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (by intro d e f; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The original nerve and the nerve of the object presentation have the same simplices. -/
def presentNerveIso (C : Type v) [EnrichedCategory V C] :
    (SSet.uliftFunctor.{max u v a, max u v}).obj (nerve C) ≅ nerve (Objects.{a} C) :=
  nerveIso.{u, v, max v a, max u v a} (up C) (down C)
    (EnrichedFunctor.ext V (fun _ ↦ rfl) (by intros; change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp))
    (EnrichedFunctor.ext V (fun _ ↦ rfl) (by intros; change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _; simp)) ≪≫ simplifyNerveLift _

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition on original ordinal simplices commutes with presentation. -/
theorem presentNerveIso_naturality (F : EnrichedFunctor V C D) :
    nerveMap.{u, v, w, max u v w} F ≫ (presentNerveIso.{u, w, max u v w} D).hom =
      (presentNerveIso.{u, v, max u v w} C).hom ≫
        originalNerveMap.{u, max v w} _ (map.{u, v, w, max u v w, max u v w} F) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  change (s.down.comp V F).comp V (up.{u, w, max u v w} D) =
    (s.down.comp V (up.{u, v, max u v w} C)).comp V (map.{u, v, w, max u v w, max u v w} F)
  rw [HigherToposTheory.EnrichedFunctor.comp_assoc, HigherToposTheory.EnrichedFunctor.comp_assoc]
  congr 1

end HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
