module

public import HigherToposTheory.Chapter5.SimplicialQuillenUniverseTransport
public import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import all HigherToposTheory.Chapter5.CoherentCollageCylinder

/-!
# The original bifibrant collage and its endpoint fibers

The original Homs and projection define a correspondence in the nerve universe.
Both endpoint inclusions give strict isomorphisms with the original interval fibers.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HigherToposTheory HomotopicalAlgebra Limits MonoidalCategory
open LeanFormalizations.Quasicategories MorphismProperty SSet Opposite
open scoped Simplicial

noncomputable section

universe u v w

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

section Nerve

variable (C : Type (max u v)) [EnrichedCategory V C]

/-- The nerve of the original enrichment, with simplices in the object universe. -/
abbrev originalNerve : W := SimplicialNerve (ForgetEnrichment V C)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of simplices by the original enriched functor. -/
abbrev originalNerveMap {D : Type (max u v)} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) : originalNerve C ⟶ originalNerve D :=
  simplicialNerveMapOfEnrichedFunctor C F

/-- The existing ordinal-thickening comparison for this actual nerve. -/
abbrev nerveLiftIso : (N).obj (lifted C) ≅ originalNerve C :=
  simplicialNerveEnrichmentULiftIso.{u, v} (ForgetEnrichment V C)

set_option backward.isDefEq.respectTransparency false in
theorem nerveLiftIso_naturality {D : Type (max u v)} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) :
    (N).map (liftFunctor C F) ≫ (nerveLiftIso D).hom =
      (nerveLiftIso C).hom ≫ originalNerveMap C F := by
  exact simplicialNerveEnrichmentULiftIso_naturality C F

theorem nerveLiftIso_vertex (s : ((N).obj (lifted C)) _⦋0⦌) :
    (simplicialNerveVertexEquiv (ForgetEnrichment V C))
        ((nerveLiftIso C).hom.app (op ⦋0⦌) s) =
      coherentNerveVertexEquiv (lifted C) s :=
  simplicialNerveEnrichmentULiftIso_vertex (ForgetEnrichment V C) s

set_option backward.isDefEq.respectTransparency false in
/-- A bijection on objects with isomorphisms on every enriched Hom induces an
isomorphism of the bundled simplicial categories. -/
def simplicialIsoOfHomIso {A B : SmallSimplicialCategory.{w}} (f : A ⟶ B)
    (e : A ≃ B) (he : ∀ a, e a = f.obj a) (hf : ∀ a b, IsIso (f.map a b)) : A ≅ B := by
  let E := EnrichedFunctor.precompEquiv (C := A) f e he hf
  let E' := EnrichedFunctor.precompEquiv (C := B) f e he hf
  let g : B ⟶ A := E.symm (𝟙 A)
  have h : f ≫ g = 𝟙 A := (EnrichedFunctor.precompEquiv_apply _ _ _ _ _).symm.trans
    (E.apply_symm_apply _)
  refine ⟨f, g, h, E'.injective ?_⟩
  simp only [E', EnrichedFunctor.precompEquiv_apply]
  change f ≫ (g ≫ f) = f ≫ 𝟙 B
  rw [← Category.assoc, h, Category.id_comp, Category.comp_id]

end Nerve

/-- The full subcategory with its original, possibly smaller, Hom universe. -/
def FullSubcategory {T : Type w} (P : T → Prop) := {x : T // P x}

instance fullSubcategoryEnriched {T : Type w} [EnrichedCategory V T] (P : T → Prop) :
    EnrichedCategory V (FullSubcategory P) where
  Hom x y := x.val ⟶[V] y.val
  id x := eId V x.val
  comp x y z := eComp V x.val y.val z.val
  id_comp x y := e_id_comp V x.val y.val
  comp_id x y := e_comp_id V x.val y.val
  assoc w x y z := e_assoc V w.val x.val y.val z.val

variable {C D : Type (max u v)} [EnrichedCategory V C] [EnrichedCategory V D]
  [ModelCategory (ForgetEnrichment V C)] [ModelCategory (ForgetEnrichment V D)]
  (F : EnrichedFunctor V C D)

attribute [local instance] liftedModel

/-- The original model's condition on objects. -/
def Bifibrant (T : Type w) [EnrichedCategory V T] [ModelCategory (ForgetEnrichment V T)]
    (t : T) : Prop :=
  IsCofibrant (ForgetEnrichment.of V t) ∧ IsFibrant (ForgetEnrichment.of V t)

abbrev BifibrantCategory (T : Type w) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] := FullSubcategory (Bifibrant T)

/-- The original Shared collage, restricted using the original model classes. -/
abbrev OriginalCollage : Type (max u v) :=
  FullSubcategory (T := SimplicialEnrichedCollage F) (Sum.elim (Bifibrant C) (Bifibrant D))

instance originalCollageEnriched : EnrichedCategory V (OriginalCollage.{u, v} F) :=
  fullSubcategoryEnriched (T := SimplicialEnrichedCollage F) (Sum.elim (Bifibrant C) (Bifibrant D))

abbrev LiftedCollage := DerivedQuillenAdjunction.collage (liftFunctor.{u, v} C F)

theorem bifibrant_lift_iff {T : Type (max u v)} [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] (x : T) :
    DerivedQuillenAdjunction.IsBifibrant (lifted.{u, v} T) x ↔ Bifibrant T x :=
  and_congr (isCofibrant_lift_iff _) (isFibrant_lift_iff _)

def bifibrantEquiv (T : Type (max u v)) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] : lifted.{u, v} (BifibrantCategory T) ≃ DerivedQuillenAdjunction.bifibrant (lifted.{u, v} T) :=
  Equiv.subtypeEquivRight (fun x ↦ (bifibrant_lift_iff x).symm)

def collageEquiv : lifted.{u, v} (OriginalCollage.{u, v} F) ≃ LiftedCollage.{u, v} F :=
  Equiv.subtypeEquivRight (fun x ↦ Sum.rec (fun x ↦ (bifibrant_lift_iff x).symm)
    (fun x ↦ (bifibrant_lift_iff x).symm) x)

set_option backward.isDefEq.respectTransparency false in
def bifibrantFunctor (T : Type (max u v)) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] :
    lifted.{u, v} (BifibrantCategory T) ⟶ DerivedQuillenAdjunction.bifibrant (lifted.{u, v} T) where
  obj := bifibrantEquiv T
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    simp only [Category.comp_id, id_tensorHom_id, Category.id_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
def bifibrantIso (T : Type (max u v)) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] :
    lifted.{u, v} (BifibrantCategory T) ≅ DerivedQuillenAdjunction.bifibrant (lifted.{u, v} T) :=
  simplicialIsoOfHomIso (bifibrantFunctor T) (bifibrantEquiv T) (fun _ ↦ rfl)
    (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _)))

def emptyLiftIso : (L).obj SimplicialEnrichedCollage.empty.{u} ≅
    SimplicialEnrichedCollage.empty.{max u v} := by
  letI : PreservesColimit (Functor.empty.{0} V) (L) := by
    unfold SSet.uliftFunctor
    infer_instance
  exact (SimplicialEnrichedCollage.emptyIsInitial.isInitialObj L _).uniqueUpToIso
    SimplicialEnrichedCollage.emptyIsInitial

set_option backward.isDefEq.respectTransparency false in
def collageHomIso (a b : lifted.{u, v} (OriginalCollage.{u, v} F)) :
    (a ⟶[W] b) ≅ (collageEquiv F a ⟶[W] collageEquiv F b) := by
  rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩
  · exact Iso.refl _
  · exact Iso.refl _
  · exact emptyLiftIso
  · exact Iso.refl _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The inclusion of the original collage after transport. Its only
nonidentity Hom comparison is the unique isomorphism on the reverse,
empty mixed Homs. -/
def collageFunctor : lifted.{u, v} (OriginalCollage.{u, v} F) ⟶ LiftedCollage.{u, v} F where
  obj := collageEquiv F
  map a b := (collageHomIso F a b).hom
  map_id a := by rcases a with ⟨a | a, ha⟩ <;> exact Category.comp_id _
  map_comp a b c := by
    rcases a with ⟨a | a, ha⟩ <;> rcases b with ⟨b | b, hb⟩ <;> rcases c with ⟨c | c, hc⟩
    all_goals first
      | (simp only [collageHomIso, Iso.refl_hom, id_tensorHom_id, Category.comp_id, Category.id_comp]; rfl)
      | (simp only [collageHomIso, Iso.refl_hom, id_tensorHom_id, Category.comp_id, Category.id_comp]
         change Functor.LaxMonoidal.μ L _ _ ≫ (L).map ((F.map a b ▷ _) ≫ _) =
           ((L).map (F.map a b) ▷ _) ≫ Functor.LaxMonoidal.μ L _ _ ≫ _
         rw [Functor.map_comp, Functor.LaxMonoidal.μ_natural_left_assoc]
         rfl)
      | (apply NatTrans.ext
         funext n
         apply ConcreteCategory.hom_ext
         intro s
         first
         | exact s.1.down.property.elim
         | exact s.2.down.property.elim)

def collageIso : lifted.{u, v} (OriginalCollage.{u, v} F) ≅ LiftedCollage.{u, v} F :=
  simplicialIsoOfHomIso (collageFunctor F) (collageEquiv F) (fun _ ↦ rfl)
    (fun a b ↦ inferInstanceAs (IsIso (collageHomIso F a b).hom))

/-- The endpoint labels inherited from the original collage. -/
def originalLabel (x : OriginalCollage.{u, v} F) : Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) x.val

set_option backward.isDefEq.respectTransparency false in
private theorem originalLabel_mono {x y : OriginalCollage.{u, v} F} (p : (x ⟶[V] y) _⦋0⦌) :
    originalLabel F x ≤ originalLabel F y := by
  rcases x with ⟨x | x, hx⟩ <;> rcases y with ⟨y | y, hy⟩
  · exact le_rfl
  · exact Fin.zero_le _
  · exact p.property.elim
  · exact le_rfl

set_option backward.isDefEq.respectTransparency false in
def labelSimplex {n : SimplexCategoryᵒᵖ}
    (s : (originalNerve.{u, v} (OriginalCollage.{u, v} F)).obj n) : n.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i ↦ originalLabel F (s.obj ⟨⟨i⟩⟩)
      monotone' := fun i j h ↦ by
        let a : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))) := ⟨⟨i⟩⟩
        let b : SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))) := ⟨⟨j⟩⟩
        let p : a ⟶ b :=
          { I := Set.Icc a.as b.as
            left := ⟨le_rfl, h⟩
            right := ⟨h, le_rfl⟩
            left_le := fun _ h ↦ h.1
            le_right := fun _ h ↦ h.2 }
        let x := SSet.unitHomEquiv _ (eHomEquiv V p)
        exact originalLabel_mono F ((s.map a b).app (op ⦋0⦌) x) }

set_option backward.isDefEq.respectTransparency false in
/-- The original walking-arrow projection, defined by the block labels of
each simplex of the nerve of the original enrichment. -/
def originalProjection : originalNerve.{u, v} (OriginalCollage.{u, v} F) ⟶ (Δ[1] : W) where
  app _ := ↾fun s ↦ stdSimplex.objEquiv.symm (labelSimplex F s)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply stdSimplex.objEquiv.injective
    rfl

/-- The lifted and original total nerves, with the original block labels. -/
def totalIso : originalNerve.{u, v} (OriginalCollage.{u, v} F) ≅ (N).obj (LiftedCollage.{u, v} F) :=
  (nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).symm ≪≫ (N).mapIso (collageIso F)

set_option backward.isDefEq.respectTransparency false in
theorem totalIso_over :
    (totalIso F).hom ≫ nerveProjection (liftFunctor.{u, v} C F) = originalProjection F := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  intro s
  change (nerveProjection (liftFunctor.{u, v} C F)).app (op ⦋0⦌)
      (((N).map (collageFunctor F)).app (op ⦋0⦌)
        ((nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).inv.app (op ⦋0⦌) s)) = _
  rw [simplicialCorrespondenceProjection_vertex, coherentNerveVertexEquiv_naturality]
  let r := (nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).inv.app (op ⦋0⦌) s
  have h := nerveLiftIso_vertex.{u, v} (OriginalCollage.{u, v} F) r
  change simplicialNerveVertexEquiv _ ((nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).hom.app (op ⦋0⦌) r) = _ at h
  rw [show (nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).hom.app (op ⦋0⦌) r = s by
    exact congrArg (fun f ↦ f s) ((nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).inv_hom_id_app (op ⦋0⦌))] at h
  have hs : (originalProjection F).app (op ⦋0⦌) s = stdSimplex.obj₀Equiv.symm
      (originalLabel F (simplicialNerveVertexEquiv (ForgetEnrichment V (OriginalCollage.{u, v} F)) s)) := by
    apply stdSimplex.obj₀Equiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hs]
  change _ = stdSimplex.obj₀Equiv.symm (originalLabel F
    ((simplicialNerveVertexEquiv (ForgetEnrichment V (OriginalCollage.{u, v} F))) s))
  rw [h, projection_endpoint]
  rcases coherentNerveVertexEquiv (lifted.{u, v} (OriginalCollage.{u, v} F)) r with ⟨x | y, hx⟩ <;> rfl

/-- The original enriched inclusion of the source. -/
def originalSourceInclusion : EnrichedFunctor V (BifibrantCategory C) (OriginalCollage.{u, v} F) where
  obj x := ⟨Sum.inl x.val, x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V C).map_comp x.val y.val z.val

/-- The original enriched inclusion of the target. -/
def originalTargetInclusion : EnrichedFunctor V (BifibrantCategory D) (OriginalCollage.{u, v} F) where
  obj y := ⟨Sum.inr y.val, y.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := (EnrichedFunctor.id V D).map_comp x.val y.val z.val

def endpointIso (T : Type (max u v)) [EnrichedCategory V T]
    [ModelCategory (ForgetEnrichment V T)] :
    originalNerve.{u, v} (BifibrantCategory T) ≅ (N).obj (bifibrant (lifted.{u, v} T)) :=
  (nerveLiftIso.{u, v} (BifibrantCategory T)).symm ≪≫ (N).mapIso (bifibrantIso T)

set_option backward.isDefEq.respectTransparency false in
theorem sourceComparison :
    originalNerveMap.{u, v} (BifibrantCategory C) (originalSourceInclusion F) ≫ (totalIso F).hom =
      (endpointIso C).hom ≫ (correspondence (liftFunctor.{u, v} C F)).sourceInclusion := by
  have h : liftFunctor.{u, v} _ (originalSourceInclusion F) ≫ collageFunctor F =
      bifibrantFunctor C ≫ sourceInclusion (liftFunctor.{u, v} C F) := by
    refine EnrichedFunctor.ext W (fun _ ↦ rfl) (fun x y ↦ ?_)
    change ((L).map (𝟙 (x.val ⟶[V] y.val)) ≫
      (collageHomIso F ((originalSourceInclusion F).obj x) ((originalSourceInclusion F).obj y)).hom) ≫
      eqToHom _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.comp_id, eqToHom_refl]
    rfl
  rw [correspondence_sourceInclusion]
  change _ ≫ (nerveLiftIso.{u, v} _).inv ≫ (N).map (collageFunctor F) =
    ((nerveLiftIso.{u, v} _).inv ≫ (N).map (bifibrantFunctor C)) ≫
      (N).map (sourceInclusion _)
  have w := nerveLiftIso_naturality.{u, v} (BifibrantCategory C) (originalSourceInclusion F)
  have w' : originalNerveMap.{u, v} (BifibrantCategory C) (originalSourceInclusion F) ≫
      (nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).inv =
        (nerveLiftIso.{u, v} (BifibrantCategory C)).inv ≫ (N).map (liftFunctor.{u, v} _ (originalSourceInclusion F)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, w', Category.assoc, ← (N).map_comp, h, (N).map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem targetComparison :
    originalNerveMap.{u, v} (BifibrantCategory D) (originalTargetInclusion F) ≫ (totalIso F).hom =
      (endpointIso D).hom ≫ (correspondence (liftFunctor.{u, v} C F)).targetInclusion := by
  have h : liftFunctor.{u, v} _ (originalTargetInclusion F) ≫ collageFunctor F =
      bifibrantFunctor D ≫ targetInclusion (liftFunctor.{u, v} C F) := by
    refine EnrichedFunctor.ext W (fun _ ↦ rfl) (fun x y ↦ ?_)
    change ((L).map (𝟙 (x.val ⟶[V] y.val)) ≫
      (collageHomIso F ((originalTargetInclusion F).obj x) ((originalTargetInclusion F).obj y)).hom) ≫
      eqToHom _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp only [Category.comp_id, eqToHom_refl]
    rfl
  rw [correspondence_targetInclusion]
  change _ ≫ (nerveLiftIso.{u, v} _).inv ≫ (N).map (collageFunctor F) =
    ((nerveLiftIso.{u, v} _).inv ≫ (N).map (bifibrantFunctor D)) ≫
      (N).map (targetInclusion _)
  have w := nerveLiftIso_naturality.{u, v} (BifibrantCategory D) (originalTargetInclusion F)
  have w' : originalNerveMap.{u, v} (BifibrantCategory D) (originalTargetInclusion F) ≫
      (nerveLiftIso.{u, v} (OriginalCollage.{u, v} F)).inv =
        (nerveLiftIso.{u, v} (BifibrantCategory D)).inv ≫ (N).map (liftFunctor.{u, v} _ (originalTargetInclusion F)) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, w', Category.assoc, ← (N).map_comp, h, (N).map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Comparison of the actual strict fibers over the same base vertex. -/
def strictFiberIso (i : Fin 2) :
    correspondenceFiber (originalProjection F) i ≅
      correspondenceFiber (nerveProjection (liftFunctor.{u, v} C F)) i :=
  asIso (pullback.map _ _ _ _ (totalIso F).hom (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, totalIso_over]) (by simp))

def originalSourceFiberIso : originalNerve.{u, v} (BifibrantCategory C) ≅
    correspondenceFiber (originalProjection F) 0 :=
  endpointIso C ≪≫ asIso (correspondence (liftFunctor.{u, v} C F)).source ≪≫ (strictFiberIso F 0).symm

def originalTargetFiberIso : originalNerve.{u, v} (BifibrantCategory D) ≅
    correspondenceFiber (originalProjection F) 1 :=
  endpointIso D ≪≫ asIso (correspondence (liftFunctor.{u, v} C F)).target ≪≫ (strictFiberIso F 1).symm

/-- The correspondence uses the original total nerve and the original
label projection, with strict fiber isomorphisms at both endpoints. -/
def originalCorrespondence :
    IntervalCorrespondence (originalNerve.{u, v} (BifibrantCategory C))
      (originalNerve.{u, v} (BifibrantCategory D)) where
  total := originalNerve.{u, v} (OriginalCollage.{u, v} F)
  projection := originalProjection F
  source := (originalSourceFiberIso F).hom
  target := (originalTargetFiberIso F).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

instance : IsIso (originalCorrespondence F).source := inferInstanceAs (IsIso (originalSourceFiberIso F).hom)

instance : IsIso (originalCorrespondence F).target := inferInstanceAs (IsIso (originalTargetFiberIso F).hom)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem strictFiberIso_fst (i : Fin 2) :
    (strictFiberIso F i).hom ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (totalIso F).hom :=
  pullback.lift_fst _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem originalCorrespondence_sourceInclusion :
    (originalCorrespondence F).sourceInclusion =
      originalNerveMap.{u, v} (BifibrantCategory C) (originalSourceInclusion F) := by
  apply (cancel_mono (totalIso F).hom).1
  rw [sourceComparison]
  simp only [IntervalCorrespondence.sourceInclusion, originalCorrespondence, originalSourceFiberIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← strictFiberIso_fst F 0, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem originalCorrespondence_targetInclusion :
    (originalCorrespondence F).targetInclusion =
      originalNerveMap.{u, v} (BifibrantCategory D) (originalTargetInclusion F) := by
  apply (cancel_mono (totalIso F).hom).1
  rw [targetComparison]
  simp only [IntervalCorrespondence.targetInclusion, originalCorrespondence, originalTargetFiberIso,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← strictFiberIso_fst F 1, Iso.inv_hom_id_assoc]
  rfl

end HigherToposTheory.SplitUniverseQuillen
