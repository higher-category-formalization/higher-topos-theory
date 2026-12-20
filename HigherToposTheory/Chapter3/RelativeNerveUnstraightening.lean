module

public import HigherToposTheory.Chapter3.RelativeNerveMixedHoms
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.SimplicialThickeningJoin
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# The relative nerve and coherent unstraightening

For a strict diagram on an ordinary category, the opposite relative nerve
maps to the actual coherent unstraightening of the objectwise opposite
diagram. A relative simplex gives an enriched cone on the reversed
indexing chain by evaluating its mixed Homs at their least original vertex.
Both objects over the base are right fibrations when the diagram is
pointwise Kan. On each original value, the mixed generator is identified
with the existing collapsed-cone projection followed by that simplex.
The cone construction is the unmarked comparison in
[HTT Remark 3.2.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.MixedPathQuotient (pt tip Thickening)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open HigherToposTheory.SimplicialPresheaf.Correspondence (asSCat old apex inclusion reverseHomIsInitial)
open scoped Simplicial MonoidalCategory CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeNerve

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {C : Type u} [SmallCategory C]

/-- The discrete simplicial enrichment of the opposite indexing category. -/
abbrev OrdinaryOppositeBase (C : Type u) [SmallCategory C] :=
  discreteSimplicialCategory (Cat.of Cᵒᵖ)

/-- The opposite enrichment of the discrete opposite category acts on
objects and arrows by ordinary unop. -/
@[expose]
def doubleDiscreteOpposite (C : Type u) [SmallCategory C] :
    EnrichedFunctor SSet.{u} (OrdinaryOppositeBase C)ᵒᵖ (discreteSimplicialCategory (Cat.of C)) where
  obj x := x.unop.unop
  map x y :=
    { app := fun _ ↦ ↾fun f ↦ (show (show Cᵒᵖ from y.unop) ⟶ (show Cᵒᵖ from x.unop) from f).unop
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        exact (congrArg Quiver.Hom.unop (discreteSimplicialHom_restrict (C := Cat.of Cᵒᵖ)
          (x := y.unop) (y := x.unop) a f)).trans
          (discreteSimplicialHom_restrict (C := Cat.of C)
            (x := x.unop.unop) (y := y.unop.unop) a f.unop).symm }
  map_id _ := by rfl
  map_comp _ _ _ := by rfl

/-- The strict objectwise opposite diagram, regarded as a simplicial
presheaf on the discretely enriched opposite category. -/
@[expose]
def ordinaryOppositePresheaf (F : C ⥤ SSet.{u}) : SimplicialPresheaf (OrdinaryOppositeBase C) :=
  (doubleDiscreteOpposite C).comp SSet.{u}
    (@ordinaryFunctorEnriched C _ SSet.{u} _ (MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u})
      (F ⋙ opFunctor))

theorem ordinaryOppositePresheaf_action_app (F : C ⥤ SSet.{u}) {d : SimplexCategoryᵒᵖ}
    (a b : C) (f : b ⟶ a) (z : (F.obj b).op.obj d) :
    ((ordinaryOppositePresheaf F).action (op a) (op b)).app d ⟨f.op, z⟩ =
      (opFunctor.map (F.map f)).app d z := by
  let A := (F.obj b).op
  let E := (F.obj a).op
  let H := @EnrichedCategory.Hom SSet.{u} _ _ (OrdinaryOppositeBase C) _ (op a) (op b)
  let k : A ⟶ E := opFunctor.map (F.map f)
  let η : H ⟶ (CategoryTheory.ihom A).obj E :=
    (ordinaryOppositePresheaf F).map (op (op b : OrdinaryOppositeBase C)) (op (op a : OrdinaryOppositeBase C))
  change (MonoidalClosed.uncurry η : A ⊗ H ⟶ E).app d ⟨z, f.op⟩ = k.app d z
  have hη : η.app d f.op = (MonoidalClosed.curry' k).app d PUnit.unit := by rfl
  rw [MonoidalClosed.uncurry_eq]
  change ((CategoryTheory.ihom.ev A).app E).app d ⟨z, η.app d f.op⟩ = k.app d z
  rw [hη]
  have h : MonoidalClosed.uncurry (MonoidalClosed.curry' k) = (ρ_ A).hom ≫ k := by
    rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry]
  rw [MonoidalClosed.uncurry_eq] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨z, PUnit.unit⟩

/-- The actual opposite-base augmentation transported along the ordinary
nerve's opposite isomorphism. -/
def ordinaryOppositeAugmentation (C : Type u) [SmallCategory C] :
    coherentRealization.obj (nerve C).op ⟶ OrdinaryOppositeBase C :=
  coherentRealization.map (nerveOpIso C).inv ≫ coherentRealizationOrdinaryAugmentation Cᵒᵖ

/-- The coherent unstraightening of the original diagram with its values
and its indexing nerve in the opposite orientation. -/
abbrev ordinaryOppositeUnstraightening (F : C ⥤ SSet.{u}) : Over (nerve C).op :=
  (ordinaryOppositePresheaf F).unstraightening (ordinaryOppositeAugmentation C)

private abbrev oldOrdinal (n : ℕ) := cosimplicialThickening.{u}.obj ⦋n⦌
private abbrev coneOrdinal (n : ℕ) := cosimplicialThickening.{u}.obj ⦋n + 1⦌

/-- The order inclusion of the old block of the cone ordinal. -/
abbrev oldInclOrder (n : ℕ) : ULift.{u} (Fin (n + 1)) →o ULift.{u} (Fin (n + 2)) :=
  ⟨fun i ↦ ULift.up i.down.castSucc, fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h⟩

/-- Inclusion of the old ordinal block into its cone ordinal. -/
abbrev relativeConeOldInclusion (n : ℕ) :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ cosimplicialThickening.{u}.obj ⦋n + 1⦌ :=
  SimplicialThickening.functor (oldInclOrder n)

private theorem oldIncl_eq (n : ℕ) :
    relativeConeOldInclusion.{u} n = cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌) :=
  congrArg SimplicialThickening.functor (show oldInclOrder.{u} n = (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌).toOrderHom.uliftMap by
    ext i : 2
    exact congrArg ULift.up (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌ i.down).symm)

private abbrev conePresheaf (n : ℕ) :=
  enrichedHomPresheaf (relativeConeOldInclusion.{u} n) (tip n)

private abbrev coneModel (n : ℕ) := asSCat (conePresheaf.{u} n)

private abbrev coneModelEvaluation (n : ℕ) : coneModel.{u} n ⟶ coneOrdinal.{u} n :=
  enrichedHomPresheafEvaluation (relativeConeOldInclusion n) (tip n)

private theorem coneModelEvaluation_full (n : ℕ) {a b : coneModel.{u} n} :
    IsIso ((coneModelEvaluation n).map a b) := by
  cases a <;> cases b
  case none.none =>
    exact SimplicialThickening.isIso_eId (tip n)
  case none.some y =>
    exact isIso_of_isInitial (reverseHomIsInitial (conePresheaf n) y)
      (simplicialThickening_isInitial_of_lt (tip n) ((relativeConeOldInclusion n).obj y)
        (show y.as.down.castSucc < Fin.last (n + 1) from Fin.castSucc_lt_last _)) _
  case some.none x =>
    change IsIso (𝟙 ((relativeConeOldInclusion n).obj x ⟶[SSet.{u}] tip n))
    infer_instance
  case some.some x y =>
    apply isIso_simplicialThickening_map
    · intro a b h
      exact Fin.castSucc_lt_castSucc_iff.mpr h
    · constructor
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨t⟩ ht
      cases t using Fin.lastCases with
      | last => exact ((Fin.castSucc_lt_last b.down).not_ge ht.2).elim
      | cast j => exact ⟨ULift.up j, rfl⟩

private theorem coneModelEvaluation_bijective (n : ℕ) : Function.Bijective (coneModelEvaluation.{u} n).obj := by
  constructor
  · intro a b h
    cases a <;> cases b
    · rfl
    · exact ((Fin.castSucc_ne_last _).symm
        (congrArg (fun t : Thickening.{u} n ↦ t.as.down) h)).elim
    · exact (Fin.castSucc_ne_last _ (congrArg (fun t : Thickening.{u} n ↦ t.as.down) h)).elim
    · exact congrArg (fun i : Fin (n + 1) ↦ some (SimplicialThickening.mk (ULift.up i)))
        (Fin.castSucc_injective _ (congrArg (fun t : Thickening.{u} n ↦ t.as.down) h))
  · rintro ⟨⟨t⟩⟩
    cases t using Fin.lastCases with
    | last => exact ⟨none, rfl⟩
    | cast i => exact ⟨some (SimplicialThickening.mk (ULift.up i)), rfl⟩

private def coneModelIso (n : ℕ) : coneModel.{u} n ≅ coneOrdinal.{u} n := by
  let e := coneModelEvaluation.{u} n
  have h := coneModelEvaluation_bijective.{u} n
  have hf := fun a b ↦ coneModelEvaluation_full n (a := a) (b := b)
  let t := existsUnique_enrichedFactor e h.injective hf (𝟙 (coneOrdinal n))
    (fun x ↦ h.surjective x)
  let g := t.choose
  have hg : g ≫ e = 𝟙 _ := t.choose_spec.1
  have : Mono e := mono_of_enrichedFullyFaithful_obj_injective e hf h.injective
  refine ⟨e, g, (cancel_mono e).mp ?_, hg⟩
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

/-- The enriched comparison on the old block uses the reversed indexing chain. -/
abbrev relativeSimplexOldChain {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ OrdinaryOppositeBase C :=
  discreteNerveChain (reverseNerveChain C x.base)

private def coneMixed {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) (i : oldOrdinal.{u} n) :
    (conePresheaf n).value i ⟶ (ordinaryOppositePresheaf F).value ((relativeSimplexOldChain x).obj i) :=
  eqToHom (congrArg (fun t : Fin (n + 1) ↦ pt.{u} t ⟶[SSet.{u}] tip n) (Fin.rev_rev i.as.down).symm) ≫
    mixedHomEvaluation x i.as.down.rev

private theorem mixedHomEvaluation_precomp_cast {F : C ⥤ SSet.{u}} {n : ℕ}
    (x : Simplex F n) {i j k l : Fin (n + 1)} (h : j ≤ i)
    (hk : k = i.rev) (hl : l = j.rev) :
    eComp SSet.{u} (pt.{u} k) (pt l) (tip n) ≫
      eqToHom (congrArg (fun a : Fin (n + 1) ↦ pt.{u} a ⟶[SSet.{u}] tip n) hk) ≫ mixedHomEvaluation x i =
        CartesianMonoidalCategory.snd _ _ ≫
          eqToHom (congrArg (fun a : Fin (n + 1) ↦ pt.{u} a ⟶[SSet.{u}] tip n) hl) ≫
          mixedHomEvaluation x j ≫ opFunctor.map (F.map (x.base.map (homOfLE h))) := by
  subst k l
  simpa only [eqToHom_refl, Category.id_comp] using mixedHomEvaluation_precomp x h

private theorem coneMixed_action {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n)
    (i j : oldOrdinal.{u} n) :
    (conePresheaf n).action i j ≫ coneMixed x i =
      ((relativeSimplexOldChain x).map i j ⊗ₘ coneMixed x j) ≫
        (ordinaryOppositePresheaf F).action ((relativeSimplexOldChain x).obj i) ((relativeSimplexOldChain x).obj j) := by
  rcases i with ⟨⟨i⟩⟩
  rcases j with ⟨⟨j⟩⟩
  let uᵢ : oldOrdinal.{u} n := ⟨⟨i⟩⟩
  let uⱼ : oldOrdinal.{u} n := ⟨⟨j⟩⟩
  erw [enrichedHomPresheaf_action (relativeConeOldInclusion n) (tip n) uᵢ uⱼ]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  let f : ComposableArrows (SimplicialThickening.Path
    (ULift.up i : ULift.{u} (Fin (n + 1))) (ULift.up j)) d.unop.len := f
  have h' : (ULift.up i : ULift.{u} (Fin (n + 1))) ≤ ULift.up j :=
    SimplicialThickening.Path.le (f.obj 0)
  have h : j.rev ≤ i.rev := Fin.rev_le_rev.2 h'
  let p := ((relativeConeOldInclusion n).map uᵢ uⱼ).app d f
  let k : x.base.obj j.rev ⟶ x.base.obj i.rev := x.base.map (homOfLE h)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app
    (mixedHomEvaluation_precomp_cast x h (Fin.rev_rev i).symm (Fin.rev_rev j).symm) d) ⟨p, g⟩
  have hf : ((relativeSimplexOldChain x).map uᵢ uⱼ).app d f = k.op := by rfl
  change (coneMixed x uᵢ).app d ((eComp SSet (pt i) (pt j) (tip n)).app d ⟨p, g⟩) =
    ((ordinaryOppositePresheaf F).action (op (x.base.obj i.rev)) (op (x.base.obj j.rev))).app d
      ⟨((relativeSimplexOldChain x).map uᵢ uⱼ).app d f, (coneMixed x uⱼ).app d g⟩
  exact he.trans ((ordinaryOppositePresheaf_action_app F _ _ k _).symm.trans
    (congrArg (fun t ↦ ((ordinaryOppositePresheaf F).action (op (x.base.obj i.rev))
      (op (x.base.obj j.rev))).app d ⟨t, (coneMixed x uⱼ).app d g⟩) hf.symm))

/-- The enriched cone classified by an actual relative simplex in the
opposite indexing nerve. -/
def relativeSimplexCoherentCone {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    cosimplicialThickening.{u}.obj ⦋n + 1⦌ ⟶ asSCat (ordinaryOppositePresheaf F) :=
  (coneModelIso n).inv ≫ correspondenceMapAlong (relativeSimplexOldChain x) (coneMixed x) (coneMixed_action x)

private theorem oldIncl_coneModelIso_inv (n : ℕ) :
    relativeConeOldInclusion.{u} n ≫ (coneModelIso n).inv = inclusion (conePresheaf n) := by
  apply (cancel_mono (coneModelIso n).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (enrichedHomPresheafEvaluation_inclusion _ _).symm

/-- The old block of the comparison is the augmented reverse indexing chain. -/
theorem relativeSimplexCoherentCone_old {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    relativeConeOldInclusion.{u} n ≫ relativeSimplexCoherentCone x = relativeSimplexOldChain x ≫ inclusion (ordinaryOppositePresheaf F) := by
  rw [relativeSimplexCoherentCone, ← Category.assoc, oldIncl_coneModelIso_inv,
    correspondenceMapAlong_inclusion]

private theorem coneModelIso_inv_tip (n : ℕ) :
    (coneModelIso.{u} n).inv.obj (tip n) = apex (conePresheaf n) :=
  congrArg (fun H : coneModel.{u} n ⟶ coneModel n ↦ H.obj (apex (conePresheaf n)))
    (coneModelIso n).hom_inv_id

/-- The new vertex of the comparison is the apex of the actual presheaf
correspondence. -/
theorem relativeSimplexCoherentCone_tip {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    (relativeSimplexCoherentCone x).obj (tip n) = apex (ordinaryOppositePresheaf F) := by
  change (correspondenceMapAlong (relativeSimplexOldChain x) (coneMixed x) (coneMixed_action x)).obj
    ((coneModelIso n).inv.obj (tip n)) = _
  rw [coneModelIso_inv_tip]
  rfl

private theorem relativeConeOldInclusion_full {n : ℕ} (i j : oldOrdinal.{u} n) :
    IsIso ((relativeConeOldInclusion n).map i j) := by
  exact coneModelEvaluation_full n (a := some i) (b := some j)

theorem relativeSimplexCoherentCone_old_obj {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n)
    (i : Fin (n + 1)) :
    (relativeSimplexCoherentCone x).obj (pt.{u} i.rev) = old (ordinaryOppositePresheaf F) (op (x.base.obj i)) := by
  have h := congrArg (fun G : oldOrdinal.{u} n ⟶ asSCat (ordinaryOppositePresheaf F) ↦
    G.obj ⟨⟨i.rev⟩⟩) (relativeSimplexCoherentCone_old x)
  exact h.trans (congrArg (fun j ↦ old (ordinaryOppositePresheaf F) (op (x.base.obj j))) (Fin.rev_rev i))

private theorem mixedHomEvaluation_transport {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n)
    {i j : Fin (n + 1)} (h : i = j) :
    (eqToHom (congrArg (fun k : Fin (n + 1) ↦ MixedHom.{u} k) h.symm) ≫ mixedHomEvaluation x i) ≫
      eqToHom (congrArg (fun k ↦ (F.obj (x.base.obj k)).op) h) = mixedHomEvaluation x j := by
  subst j
  rw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]

/-- The mixed Hom of the cone is the already constructed evaluation of the
appropriate initial segment of the original relative simplex. -/
theorem relativeSimplexCoherentCone_mixed {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n)
    (i : Fin (n + 1)) :
    homMap (relativeSimplexCoherentCone x)
      (relativeSimplexCoherentCone_old_obj x i) (relativeSimplexCoherentCone_tip x) =
        mixedHomEvaluation x i := by
  let P := conePresheaf.{u} n
  let Q := ordinaryOppositePresheaf F
  let a : oldOrdinal.{u} n := ⟨⟨i.rev⟩⟩
  let g := correspondenceMapAlong (relativeSimplexOldChain x) (coneMixed x) (coneMixed_action x)
  have h : coneModelEvaluation n ≫ relativeSimplexCoherentCone x = g := by
    change (coneModelIso n).hom ≫ (coneModelIso n).inv ≫ g = g
    exact Iso.hom_inv_id_assoc _ _
  have hq : g.obj (old P a) = old Q (op (x.base.obj i)) :=
    congrArg (fun j ↦ old Q (op (x.base.obj j))) (Fin.rev_rev i)
  have w := homMap_comp (F := coneModelEvaluation n) (G := relativeSimplexCoherentCone x) (H := g)
    h (a := old P a) (b := apex P) rfl rfl (relativeSimplexCoherentCone_old_obj x i)
      (relativeSimplexCoherentCone_tip x) hq rfl
  change (𝟙 _ ≫ 𝟙 _) ≫ _ = _ at w
  simp only [Category.id_comp] at w
  refine w.trans ?_
  exact mixedHomEvaluation_transport x (Fin.rev_rev i)

private theorem oldIncl_thickeningMap {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) :
    relativeConeOldInclusion.{u} m ≫ MixedPathQuotient.thickeningMap a =
      cosimplicialThickening.map a ≫ relativeConeOldInclusion n := by
  rw [oldIncl_eq, oldIncl_eq]
  change cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌) ≫
    cosimplicialThickening.map (MixedPathQuotient.coneMap a) =
      cosimplicialThickening.map a ≫ cosimplicialThickening.map (AugmentedSimplexCategory.inl' ⦋n⦌ ⦋0⦌)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg cosimplicialThickening.map (AugmentedSimplexCategory.inl_comp_tensorHom
    (x₁ := .of ⦋m⦌) (y₁ := .of ⦋n⦌) (x₂ := .of ⦋0⦌) (y₂ := .of ⦋0⦌) a (𝟙 _))

private theorem reverseNerveChain_restrict {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ComposableArrows C n) :
    reverseNerveChain C ((nerve C).map a.op c) =
      (nerve Cᵒᵖ).map (SimplexCategory.rev.map a).op (reverseNerveChain C c) := by
  let b := SimplexCategory.rev.map a
  have h := (nerveOpIso C).inv.naturality_apply b.op
    (opObjEquiv.symm c : (nerve C).op.obj (op ⦋n⦌))
  have e : (nerve C).op.map b.op (opObjEquiv.symm c) = opObjEquiv.symm ((nerve C).map a.op c) :=
    (op_map (nerve C) b.op (opObjEquiv.symm c)).trans
      (congrArg (fun t : ⦋m⦌ ⟶ ⦋n⦌ ↦ opObjEquiv.symm ((nerve C).map t.op c))
        (SimplexCategory.rev_map_rev_map a))
  exact (nerveOpIso_inv_app C ((nerve C).map a.op c)).symm.trans
    ((congrArg ((nerveOpIso C).inv.app (op ⦋m⦌)) e.symm).trans (h.trans
      (congrArg (fun y : (nerve Cᵒᵖ).obj (op ⦋n⦌) ↦ (nerve Cᵒᵖ).map b.op y) (nerveOpIso_inv_app C c))))

private theorem relativeSimplexOldChain_restrict {F : C ⥤ SSet.{u}} {m n : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (x : Simplex F n) :
    relativeSimplexOldChain (x.restrict a) =
      cosimplicialThickening.map (SimplexCategory.rev.map a) ≫ relativeSimplexOldChain x := by
  change discreteNerveChain (reverseNerveChain C ((nerve C).map a.op x.base)) = _
  rw [reverseNerveChain_restrict]
  exact (nerveToDiscreteSimplicialNerve Cᵒᵖ).naturality_apply (SimplexCategory.rev.map a).op
    (reverseNerveChain C x.base)

private theorem eId_cast {A : SmallSimplicialCategory.{u}} {a b : A} (h : a = b) :
    eId SSet.{u} a ≫ eqToHom (show (a ⟶[SSet.{u}] a) = (b ⟶[SSet.{u}] b) by rw [h]) =
      eId SSet.{u} b := by
  subst b
  exact Category.comp_id _

private theorem coneOrdinal_hom_ext {n : ℕ} {A : SmallSimplicialCategory.{u}}
    {f g : coneOrdinal.{u} n ⟶ A}
    (h₀ : relativeConeOldInclusion n ≫ f = relativeConeOldInclusion n ≫ g)
    (h₁ : f.obj (tip n) = g.obj (tip n))
    (hm : ∀ i : Fin (n + 1), homMap f
        (congrArg (fun h : oldOrdinal.{u} n ⟶ A ↦ h.obj ⟨⟨i⟩⟩) h₀) h₁ = g.map (pt i) (tip n)) :
    f = g := by
  let e := coneModelEvaluation.{u} n
  have hi := (coneModelEvaluation_bijective n).surjective
  have ho (a : coneOrdinal.{u} n) : f.obj a = g.obj a := by
    obtain ⟨a, rfl⟩ := hi a
    cases a with
    | none => exact h₁
    | some i => exact congrArg (fun h : oldOrdinal.{u} n ⟶ A ↦ h.obj i) h₀
  refine EnrichedFunctor.ext SSet.{u} ho fun a b ↦ ?_
  obtain ⟨a, rfl⟩ := hi a
  obtain ⟨b, rfl⟩ := hi b
  cases a <;> cases b
  case none.none =>
    change homMap f h₁ h₁ = g.map (tip n) (tip n)
    have : IsIso (eId SSet.{u} (tip n)) := SimplicialThickening.isIso_eId _
    apply (cancel_epi (eId SSet.{u} (tip n))).1
    change eId SSet.{u} (tip n) ≫ (f.map (tip n) (tip n) ≫ eqToHom _) =
      eId SSet.{u} (tip n) ≫ g.map (tip n) (tip n)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (f.map_id (tip n)))).trans
      ((eId_cast h₁).trans (g.map_id (tip n)).symm)
  case none.some b =>
    exact (simplicialThickening_isInitial_of_lt (tip n) (e.obj (some b))
      (show b.as.down.castSucc < Fin.last (n + 1) from Fin.castSucc_lt_last _)).hom_ext _ _
  case some.none a =>
    exact hm a.as.down
  case some.some a b =>
    have : IsIso ((relativeConeOldInclusion n).map a b) := relativeConeOldInclusion_full a b
    apply (cancel_epi ((relativeConeOldInclusion n).map a b)).1
    change (relativeConeOldInclusion n).map a b ≫ homMap f (ho (e.obj (some a))) (ho (e.obj (some b))) =
      (relativeConeOldInclusion n).map a b ≫ g.map _ _
    have he := homMap_congr_functor h₀ (x := a) (y := b) (ho (e.obj (some a))) (ho (e.obj (some b))) rfl rfl
    have hf := homMap_comp (F := relativeConeOldInclusion n) (G := f)
      (H := relativeConeOldInclusion n ≫ f) rfl rfl rfl (ho (e.obj (some a))) (ho (e.obj (some b)))
      (ho (e.obj (some a))) (ho (e.obj (some b)))
    have hg := homMap_comp (F := relativeConeOldInclusion n) (G := g)
      (H := relativeConeOldInclusion n ≫ g) rfl (a := a) (b := b) rfl rfl rfl rfl rfl rfl
    simpa only [homMap, eqToHom_refl, Category.comp_id] using hf.trans (he.trans hg.symm)

private theorem homMap_cancel_transport {A D : SmallSimplicialCategory.{u}} {G H : A ⟶ D}
    {x y : A} {s t : D} (hx : G.obj x = H.obj x) (hy : G.obj y = H.obj y)
    (hs : H.obj x = s) (ht : H.obj y = t)
    (w : homMap G (hx.trans hs) (hy.trans ht) = homMap H hs ht) :
    homMap G hx hy = H.map x y := by
  apply (cancel_mono (eqToHom (show (H.obj x ⟶[SSet.{u}] H.obj y) = (s ⟶[SSet.{u}] t) by
    rw [hs, ht]))).1
  simpa only [homMap, Category.assoc, eqToHom_trans] using w

private theorem thickeningMap_pt_rev {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    (MixedPathQuotient.thickeningMap.{u} (SimplexCategory.rev.map a)).obj (pt i.rev) =
      pt (a.toOrderHom i).rev :=
  (MixedPathQuotient.thickeningMap_pt (SimplexCategory.rev.map a) i.rev).trans
    (congrArg pt (by simp [SimplexCategory.rev_map_apply]))

private theorem mixedHomReindex_homMap {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    mixedHomReindex.{u} a i =
      homMap (A := coneOrdinal.{u} m) (B := coneOrdinal.{u} n)
        (MixedPathQuotient.thickeningMap (SimplexCategory.rev.map a)) (thickeningMap_pt_rev a i)
        (MixedPathQuotient.thickeningMap_tip (SimplexCategory.rev.map a)) := by
  unfold mixedHomReindex MixedPathQuotient.pathMap homMap
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- The enriched cone construction commutes with all ordinal operators,
with reversal on the operator of the original relative simplex. -/
theorem relativeSimplexCoherentCone_restrict {F : C ⥤ SSet.{u}} {m n : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (x : Simplex F n) :
    MixedPathQuotient.thickeningMap.{u} (SimplexCategory.rev.map a) ≫ relativeSimplexCoherentCone x =
      relativeSimplexCoherentCone (x.restrict a) := by
  let b := SimplexCategory.rev.map a
  let T : coneOrdinal.{u} m ⟶ coneOrdinal.{u} n := MixedPathQuotient.thickeningMap b
  let y := x.restrict a
  have h₀ : relativeConeOldInclusion m ≫ (T ≫ relativeSimplexCoherentCone x) =
      relativeConeOldInclusion m ≫ relativeSimplexCoherentCone y := by
    calc
      _ = (relativeConeOldInclusion m ≫ T) ≫ relativeSimplexCoherentCone x := (Category.assoc _ _ _).symm
      _ = (cosimplicialThickening.map b ≫ relativeConeOldInclusion n) ≫ relativeSimplexCoherentCone x :=
        congrArg (· ≫ relativeSimplexCoherentCone x) (oldIncl_thickeningMap b)
      _ = cosimplicialThickening.map b ≫ (relativeSimplexOldChain x ≫ inclusion (ordinaryOppositePresheaf F)) :=
        (Category.assoc _ _ _).trans (congrArg (cosimplicialThickening.map b ≫ ·)
          (relativeSimplexCoherentCone_old x))
      _ = _ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inclusion (ordinaryOppositePresheaf F))
        (relativeSimplexOldChain_restrict a x).symm).trans (relativeSimplexCoherentCone_old y).symm)
  have h₁ : (T ≫ relativeSimplexCoherentCone x).obj (tip m) =
      (relativeSimplexCoherentCone y).obj (tip m) :=
    (congrArg (relativeSimplexCoherentCone x).obj (MixedPathQuotient.thickeningMap_tip b)).trans
      ((relativeSimplexCoherentCone_tip x).trans (relativeSimplexCoherentCone_tip y).symm)
  apply coneOrdinal_hom_ext h₀ h₁
  intro t
  obtain ⟨i, rfl⟩ : ∃ i, i.rev = t := ⟨t.rev, Fin.rev_rev t⟩
  apply homMap_cancel_transport _ h₁ (relativeSimplexCoherentCone_old_obj y i) (relativeSimplexCoherentCone_tip y)
  have h := homMap_comp (F := T) (G := relativeSimplexCoherentCone x)
    (H := T ≫ relativeSimplexCoherentCone x) rfl (thickeningMap_pt_rev a i) (MixedPathQuotient.thickeningMap_tip b)
    (relativeSimplexCoherentCone_old_obj x (a.toOrderHom i)) (relativeSimplexCoherentCone_tip x)
    ((congrArg (relativeSimplexCoherentCone x).obj (thickeningMap_pt_rev a i)).trans
      (relativeSimplexCoherentCone_old_obj x (a.toOrderHom i)))
    ((congrArg (relativeSimplexCoherentCone x).obj (MixedPathQuotient.thickeningMap_tip b)).trans
      (relativeSimplexCoherentCone_tip x))
  exact h.symm.trans ((congrArg₂ (· ≫ ·) (mixedHomReindex_homMap a i).symm
    (relativeSimplexCoherentCone_mixed x (a.toOrderHom i))).trans
      ((mixedHomEvaluation_restrict a x i).symm.trans (relativeSimplexCoherentCone_mixed y i).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The cone of an original relative simplex commutes with a transformation
of its strict diagram via the original opposed value components. -/
theorem relativeSimplexCoherentCone_map {F G : C ⥤ SSet.{u}} (η : F ⟶ G)
    (a : (ordinaryOppositePresheaf F).Transformation (ordinaryOppositePresheaf G))
    (ha : ∀ c : C, SimplicialPresheaf.Transformation.mapValue a (op c) = opFunctor.map (η.app c))
    {n : ℕ} (x : Simplex F n) :
    relativeSimplexCoherentCone x ≫ SimplicialPresheaf.Correspondence.map a =
      relativeSimplexCoherentCone ((relativeNerveMap η).app (op ⦋n⦌) x) := by
  let P := ordinaryOppositePresheaf F
  let Q := ordinaryOppositePresheaf G
  let A := SimplicialPresheaf.Correspondence.map a
  let y : Simplex G n := (relativeNerveMap η).app (op ⦋n⦌) x
  have h₀ : relativeConeOldInclusion n ≫ (relativeSimplexCoherentCone x ≫ A) =
      relativeConeOldInclusion n ≫ relativeSimplexCoherentCone y := by
    rw [← Category.assoc, relativeSimplexCoherentCone_old, Category.assoc,
      SimplicialPresheaf.Correspondence.inclusion_map, relativeSimplexCoherentCone_old]
    rfl
  have h₁ : (relativeSimplexCoherentCone x ≫ A).obj (tip n) =
      (relativeSimplexCoherentCone y).obj (tip n) := by
    change A.obj ((relativeSimplexCoherentCone x).obj (tip n)) = _
    rw [relativeSimplexCoherentCone_tip, relativeSimplexCoherentCone_tip]
    rfl
  apply coneOrdinal_hom_ext h₀ h₁
  intro t
  obtain ⟨i, rfl⟩ : ∃ i, i.rev = t := ⟨t.rev, Fin.rev_rev t⟩
  apply homMap_cancel_transport _ h₁ (relativeSimplexCoherentCone_old_obj y i)
    (relativeSimplexCoherentCone_tip y)
  have h := homMap_comp (F := relativeSimplexCoherentCone x) (G := A)
    (H := relativeSimplexCoherentCone x ≫ A) rfl
    (relativeSimplexCoherentCone_old_obj x i) (relativeSimplexCoherentCone_tip x)
    (c := old P (op (x.base.obj i))) (d := apex P) (s := old Q (op (x.base.obj i))) (t := apex Q)
    rfl rfl
    ((congrArg A.obj (relativeSimplexCoherentCone_old_obj x i)).trans rfl)
    ((congrArg A.obj (relativeSimplexCoherentCone_tip x)).trans rfl)
  rw [relativeSimplexCoherentCone_mixed] at h
  change (mixedHomEvaluation x i ≫ SimplicialPresheaf.Transformation.mapValue a (op (x.base.obj i))) = _ at h
  rw [ha, mixedHomEvaluation_map] at h
  exact h.symm.trans (relativeSimplexCoherentCone_mixed y i).symm

private theorem nerveConeSimplex_map {D : SmallSimplicialCategory.{u}} {m n : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (G : cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ D) :
    SSet.yonedaEquiv (stdSimplex.{u}.map a ≫ SSet.yonedaEquiv.symm
      (G : (simplicialNerveFunctor.obj D).obj (op ⦋n⦌))) =
        (show (simplicialNerveFunctor.obj D).obj (op ⦋m⦌) from cosimplicialThickening.map a ≫ G) := by
  let t : (simplicialNerveFunctor.obj D).obj (op ⦋n⦌) := G
  let g : (Δ[n] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D := SSet.yonedaEquiv.symm t
  have hg : SSet.yonedaEquiv g = t := Equiv.apply_symm_apply _ t
  exact (SSet.yonedaEquiv_naturality a g).symm.trans
    (congrArg ((simplicialNerveFunctor.obj D).map a.op) hg)

private abbrev coneExtension {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    simplicialJoin (Δ[n] : SSet.{u}) Δ[0] ⟶ simplicialNerveFunctor.obj (asSCat (ordinaryOppositePresheaf F)) :=
  (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm (relativeSimplexCoherentCone x)

private theorem coneExtension_apex {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ coneExtension x =
      coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F)) := by
  rw [← Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  refine (nerveConeSimplex_map _ (relativeSimplexCoherentCone x)).trans ?_
  apply (coherentNerveVertexEquiv _).injective
  erw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
  have h : (cosimplicialThickening.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌)).obj
      (SimplicialThickening.mk (ULift.up 0)) = tip n :=
    congrArg (fun a ↦ SimplicialThickening.mk (ULift.up a))
      (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ 0)
  exact (congrArg (relativeSimplexCoherentCone x).obj h).trans (relativeSimplexCoherentCone_tip x)

private theorem coneExtension_restrict {F : C ⥤ SSet.{u}} {m n : ℕ}
    (b : ⦋m⦌ ⟶ ⦋n⦌) (x : Simplex F n) :
    simplicialJoinBifunctor.map (stdSimplex.{u}.map b ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ coneExtension x =
      coneExtension (x.restrict (SimplexCategory.rev.map b)) := by
  rw [← Category.assoc, ← stdSimplex.{u}.map_id ⦋0⦌, simplicialJoinStdIso_naturality, Category.assoc]
  congr 1
  apply SSet.yonedaEquiv.injective
  refine (nerveConeSimplex_map _ (relativeSimplexCoherentCone x)).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  change MixedPathQuotient.thickeningMap.{u} b ≫ relativeSimplexCoherentCone x =
    relativeSimplexCoherentCone (x.restrict (SimplexCategory.rev.map b))
  simpa only [SimplexCategory.rev_map_rev_map] using
    relativeSimplexCoherentCone_restrict (SimplexCategory.rev.map b) x

private def coneSliceSimplex {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    (simplicialOvercategory (coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F)))).obj (op ⦋n⦌) :=
  (simplicialOvercategorySimplexEquiv _ ⦋n⦌).symm ⟨coneExtension x, coneExtension_apex x⟩

/-- A relative simplex, read in the opposite orientation, determines the
corresponding simplex in the actual coherent nerve slice. -/
def relativeNerveCoherentSliceMap (F : C ⥤ SSet.{u}) :
    (relativeNerve F).op ⟶
      simplicialOvercategory (coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F))) where
  app _ := ↾fun x ↦ coneSliceSimplex (opObjEquiv x)
  naturality {d e} b := by
    ext x
    apply (simplicialOvercategorySimplexEquiv _ e.unop).injective
    apply Subtype.ext
    erw [simplicialOvercategorySimplexEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (coneExtension_restrict b.unop (opObjEquiv x)).symm

/-- On a standard probe the map into the slice is represented by the
assembled enriched cone of that relative simplex. -/
theorem relativeNerveCoherentSliceMap_generator {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    (simplicialOvercategoryHomEquiv
      (coherentUnstraighteningNervePoint (D := asSCat (ordinaryOppositePresheaf F))
        (apex (ordinaryOppositePresheaf F))) (Δ[n] : SSet.{u})
      (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ relativeNerveCoherentSliceMap F)).val =
        (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm (relativeSimplexCoherentCone x) := by
  rw [simplicialOvercategoryHomEquiv_stdSimplex]
  have h : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫
      relativeNerveCoherentSliceMap F) = coneSliceSimplex x :=
    (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((relativeNerveCoherentSliceMap F).app (op ⦋n⦌))
        (Equiv.apply_symm_apply _ _)).trans rfl)
  change ((simplicialOvercategorySimplexEquiv _ ⦋n⦌)
    (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ relativeNerveCoherentSliceMap F))).val = _
  rw [h, coneSliceSimplex, Equiv.apply_symm_apply]

private theorem coneExtension_base {F : C ⥤ SSet.{u}} {n : ℕ} (x : Simplex F n) :
    simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0] ≫ coneExtension x =
      SSet.yonedaEquiv.symm (reverseNerveChain C x.base : (nerve Cᵒᵖ) _⦋n⦌) ≫
        nerveToDiscreteSimplicialNerve Cᵒᵖ ≫ simplicialNerveFunctor.map (inclusion (ordinaryOppositePresheaf F)) := by
  rw [← Category.assoc, simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective
  refine (nerveConeSimplex_map _ (relativeSimplexCoherentCone x)).trans ?_
  rw [← oldIncl_eq, relativeSimplexCoherentCone_old]
  exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg
    (fun b : (nerve Cᵒᵖ) _⦋n⦌ ↦ (nerveToDiscreteSimplicialNerve Cᵒᵖ ≫
      simplicialNerveFunctor.map (inclusion (ordinaryOppositePresheaf F))).app (op ⦋n⦌) b)
    (Equiv.apply_symm_apply _ _))).symm

private theorem oppositeAugmentation_mate (F : C ⥤ SSet.{u}) :
    (coherentRealizationAdjunction.homEquiv _ _)
        (ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F)) =
      (nerveOpIso C).inv ≫ nerveToDiscreteSimplicialNerve Cᵒᵖ ≫
        simplicialNerveFunctor.map (inclusion (ordinaryOppositePresheaf F)) := by
  rw [ordinaryOppositeAugmentation, Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply]

/-- Projecting the opposite relative nerve's comparison to the coherent
base recovers its original base chain under the ordinary nerve comparison. -/
theorem relativeNerveCoherentSliceMap_projection (F : C ⥤ SSet.{u}) :
    relativeNerveCoherentSliceMap F ≫
      simplicialOvercategoryProjection (coherentUnstraighteningNervePoint
        (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F))) =
    opFunctor.map (relativeNerveProjection F) ≫ (coherentRealizationAdjunction.homEquiv _ _)
      (ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F)) := by
  rw [oppositeAugmentation_mate]
  ext d t
  rcases d with ⟨⟨n⟩⟩
  let x : Simplex F n := opObjEquiv t
  let p := coherentUnstraighteningNervePoint
    (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F))
  let y : (Δ[n] : SSet.{u}) ⟶ simplicialOvercategory p := SSet.yonedaEquiv.symm (coneSliceSimplex x)
  have h := simplicialOvercategoryProjection_homEquiv p y
  have he : (simplicialOvercategoryHomEquiv p Δ[n] y).val = coneExtension x := by
    rw [simplicialOvercategoryHomEquiv_stdSimplex, simplicialOvercategoryStdHomEquiv, Equiv.trans_apply,
      show SSet.yonedaEquiv y = coneSliceSimplex x from Equiv.apply_symm_apply _ _,
      coneSliceSimplex, Equiv.apply_symm_apply]
  have hh := h.trans (congrArg ((simplicialJoinInl Δ[n] Δ[0]) ≫ ·) he)
  have hk := congrArg (SSet.yonedaEquiv (n := ⦋n⦌)) (hh.trans (coneExtension_base x))
  change (simplicialOvercategoryProjection p).app (op ⦋n⦌) (coneSliceSimplex x) =
    (nerveToDiscreteSimplicialNerve Cᵒᵖ ≫ simplicialNerveFunctor.map (inclusion (ordinaryOppositePresheaf F))).app
      (op ⦋n⦌) ((nerveOpIso C).inv.app (op ⦋n⦌) (opObjEquiv.symm x.base))
  have h₁ : SSet.yonedaEquiv (y ≫ simplicialOvercategoryProjection p) =
      (simplicialOvercategoryProjection p).app (op ⦋n⦌) (coneSliceSimplex x) :=
    (SSet.yonedaEquiv_comp _ _).trans (congrArg (fun z ↦ (simplicialOvercategoryProjection p).app
      (op ⦋n⦌) z) (Equiv.apply_symm_apply _ _))
  have h₂ := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm
    (reverseNerveChain C x.base : (nerve Cᵒᵖ) _⦋n⦌))
      (nerveToDiscreteSimplicialNerve Cᵒᵖ ≫ simplicialNerveFunctor.map (inclusion (ordinaryOppositePresheaf F)))
  exact h₁.symm.trans (hk.trans (h₂.trans (congrArg
    ((nerveToDiscreteSimplicialNerve Cᵒᵖ ≫ simplicialNerveFunctor.map
      (inclusion (ordinaryOppositePresheaf F))).app (op ⦋n⦌))
        ((Equiv.apply_symm_apply _ _).trans (nerveOpIso_inv_app C x.base).symm))))

/-- The simplexwise maps assemble to a map over the actual opposite
indexing nerve into the Book's coherent unstraightening. -/
def relativeNerveToCoherentUnstraightening (F : C ⥤ SSet.{u}) :
    Over.mk (opFunctor.map (relativeNerveProjection F)) ⟶ ordinaryOppositeUnstraightening F :=
  Over.homMk (pullback.lift (relativeNerveCoherentSliceMap F) (opFunctor.map (relativeNerveProjection F))
    (relativeNerveCoherentSliceMap_projection F)) (pullback.lift_snd _ _ _)

@[reassoc]
theorem relativeNerveToCoherentUnstraightening_left_fst (F : C ⥤ SSet.{u}) :
    (relativeNerveToCoherentUnstraightening F).left ≫ pullback.fst
      (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint
        (D := asSCat (ordinaryOppositePresheaf F)) (apex (ordinaryOppositePresheaf F))))
      ((coherentRealizationAdjunction.homEquiv _ _)
        (ordinaryOppositeAugmentation C ≫ inclusion (ordinaryOppositePresheaf F))) =
      relativeNerveCoherentSliceMap F :=
  pullback.lift_fst _ _ _

/-- The point of the opposite ordinary nerve coming from an original index. -/
@[expose]
def ordinaryOppositeNervePoint (a : C) : (Δ[0] : SSet.{u}) ⟶ (nerve C).op :=
  SSet.const (opObjEquiv.symm (nerveEquiv.symm a))

/-- The original value in the opposite orientation is isomorphic to the
strict fiber of the opposite relative nerve at the specified vertex. -/
def ordinaryOppositeRelativeNerveFiberIso (F : C ⥤ SSet.{u}) (a : C) :
    (F.obj a).op ≅
      pullback (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeNervePoint a) :=
  opFunctor.mapIso (relativeNerveFiberIso F a).symm ≪≫
    oppositeVertexFiberIso (relativeNerveProjection F) (nerveEquiv.symm a)

/-- The first projection of the opposite strict-fiber isomorphism is the
opposite of the original value inclusion. -/
@[reassoc]
theorem ordinaryOppositeRelativeNerveFiberIso_hom_fst (F : C ⥤ SSet.{u}) (a : C) :
    (ordinaryOppositeRelativeNerveFiberIso F a).hom ≫
        pullback.fst (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeNervePoint a) =
      opFunctor.map (relativeNerveFiberInclusion F a) := by
  have h : (relativeNerveFiberIso F a).symm.hom ≫
      pullback.fst (relativeNerveProjection F) (SSet.const (nerveEquiv.symm a)) =
        relativeNerveFiberInclusion F a :=
    (isPullback_relativeNerveFiber F a).isoPullback_hom_fst
  change opFunctor.map (relativeNerveFiberIso F a).symm.hom ≫
    (oppositeVertexFiberIso (relativeNerveProjection F) (nerveEquiv.symm a)).hom ≫ _ = _
  exact (congrArg (opFunctor.map (relativeNerveFiberIso F a).symm.hom ≫ ·)
    (oppositeVertexFiberIso_hom_fst (relativeNerveProjection F) (nerveEquiv.symm a))).trans
      ((opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map h))

/-- The augmented label of the actual opposite vertex is its original
index in the discrete opposite category. -/
theorem ordinaryOppositeAugmentation_vertex (a : C) :
    (ordinaryOppositeAugmentation C).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
        (opObjEquiv.symm (nerveEquiv.symm a) : (nerve C).op _⦋0⦌)) = op a := by
  let x : (nerve C).op _⦋0⦌ := opObjEquiv.symm (nerveEquiv.symm a)
  have h : (nerveOpIso C).inv.app (op ⦋0⦌) x = nerveEquiv.symm (op a) := by
    refine (nerveOpIso_inv_app C (nerveEquiv.symm a)).trans ?_
    apply ComposableArrows.ext₀
    rfl
  change (coherentRealizationOrdinaryAugmentation Cᵒᵖ).obj
    ((coherentRealization.map (nerveOpIso C).inv).obj
      (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso x)) = op a
  exact (congrArg (coherentRealizationOrdinaryAugmentation Cᵒᵖ).obj
    ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso
      (nerveOpIso C).inv x).trans (congrArg (RightMappingComparison.vertex coherentRealization
        coherentRealizationObjectsIso) h))).trans (coherentRealizationOrdinaryAugmentation_vertex (op a))

private theorem oppositeFiberInclusion_projection (F : C ⥤ SSet.{u}) (a : C) :
    opFunctor.map (relativeNerveFiberInclusion F a) ≫ opFunctor.map (relativeNerveProjection F) =
      (opFunctor.map (stdSimplex.isTerminalObj₀.from (F.obj a)) ≫ (stdSimplex.opIso ⦋0⦌).hom) ≫
        ordinaryOppositeNervePoint a := by
  have h := congrArg opFunctor.map (isPullback_relativeNerveFiber F a).w
  rw [Functor.map_comp, Functor.map_comp] at h
  have hs := opFunctor_map_const_vertex (X := nerve C)
    (show (nerve C) _⦋0⦌ from nerveEquiv.symm a)
  exact h.trans ((congrArg
    (opFunctor.map (stdSimplex.isTerminalObj₀.from (F.obj a)) ≫ ·) hs).trans (Category.assoc _ _ _).symm)

/-- The comparison restricted along the strict fiber at the index `a`.
The source is the opposite of the actual diagram value, and the target is
the pullback of the actual coherent unstraightening. -/
def relativeNerveCoherentFiberMap (F : C ⥤ SSet.{u}) (a : C) :
    (F.obj a).op ⟶ pullback (ordinaryOppositeUnstraightening F).hom (ordinaryOppositeNervePoint a) :=
  pullback.lift (opFunctor.map (relativeNerveFiberInclusion F a) ≫
    (relativeNerveToCoherentUnstraightening F).left)
    (opFunctor.map (stdSimplex.isTerminalObj₀.from (F.obj a)) ≫ (stdSimplex.opIso ⦋0⦌).hom)
    (by
      rw [Category.assoc, Over.w]
      exact oppositeFiberInclusion_projection F a)

@[reassoc]
theorem relativeNerveCoherentFiberMap_fst (F : C ⥤ SSet.{u}) (a : C) :
    relativeNerveCoherentFiberMap F a ≫ pullback.fst (ordinaryOppositeUnstraightening F).hom
      (ordinaryOppositeNervePoint a) =
      opFunctor.map (relativeNerveFiberInclusion F a) ≫ (relativeNerveToCoherentUnstraightening F).left :=
  pullback.lift_fst _ _ _

private theorem opYonedaSimplex {X : SSet.{u}} {n : ℕ} (x : X.op _⦋n⦌) :
    (stdSimplex.opIso ⦋n⦌).inv ≫ opFunctor.map (SSet.yonedaEquiv.symm (opObjEquiv x)) =
      SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply]
  apply opObjEquiv.injective
  have h : opObjEquiv (SSet.yonedaEquiv ((stdSimplex.opIso.{u} ⦋n⦌).inv)) =
      SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) := by
    apply stdSimplex.ext
    intro j
    change opObjEquiv (stdSimplex.opObjEquiv.{u,u}.symm
      (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))) j = (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) j
    rw [stdSimplex.opObjEquiv_opObjEquiv_symm_apply.{u,u}]
    exact Fin.rev_rev j
  rw [Equiv.apply_symm_apply, h]
  exact SSet.yonedaEquiv_symm_app_id _

/-- On a simplex of a strict fiber, the mixed Hom from the first reversed
vertex is the Book's maximum projection on the actual mixed Hom of the
standard collapsed cone, followed by the opposite simplex. -/
theorem relativeNerveCoherentFiber_generator {F : C ⥤ SSet.{u}} (a : C) {n : ℕ}
    (v : (F.obj a).op _⦋n⦌) :
    mixedHomEvaluation (constantBaseSimplex F a ⦋n⦌ (opObjEquiv v)) (Fin.last n) =
      homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso n)
        (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso
          coherentRealizationStdSimplexIso (Fin.last n).rev)
        (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso n) ≫
      (rightMappingCoherentWeightProjection coherentRealizationObjectsIso coherentRealizationStdSimplexIso
        coherentRightMapping_preserves).app ⦋n⦌ ≫ SSet.yonedaEquiv.symm v := by
  let p : (Δ[n] : SSet.{u}) ⟶ F.obj a := SSet.yonedaEquiv.symm (opObjEquiv v)
  have h : prefixInclusion (le_refl n) = 𝟙 ⦋n⦌ := by
    ext i : 3
    rfl
  have hv : (constantBaseSimplex F a ⦋n⦌ (opObjEquiv v)).value (Fin.last n) = p := by
    change stdSimplex.{u}.map (prefixInclusion (le_refl n)) ≫ p = p
    exact ((congrArg (fun f ↦ stdSimplex.{u}.map f ≫ p) h).trans
      (congrArg (· ≫ p) (stdSimplex.{u}.map_id _))).trans (Category.id_comp _)
  unfold mixedHomEvaluation
  rw [hv, mixedHomPrefix_last_coherentWeight]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (opYonedaSimplex v))))

/-- The two objects compared by the relative nerve map are right fibrations
when the original strict diagram takes values in Kan complexes. -/
theorem relativeNerveToCoherentUnstraightening_rightFibrations (F : C ⥤ SSet.{u})
    (hF : ∀ a, (F.obj a).KanComplex) :
    rightFibrations (opFunctor.map (relativeNerveProjection F)) ∧
      rightFibrations (ordinaryOppositeUnstraightening F).hom := by
  refine ⟨(leftFibrations_iff_op_rightFibrations _).1 (leftFibrations_relativeNerveProjection F hF), ?_⟩
  let P : SimplicialPresheafDiagram (OrdinaryOppositeBase C) := ⟨ordinaryOppositePresheaf F⟩
  let : ∀ a, (P.presheaf.value a).KanComplex := fun a ↦ by
    let : (F.obj a.unop).KanComplex := hF a.unop
    exact inferInstanceAs ((F.obj a.unop).op.KanComplex)
  exact (isRightFibration_iff_rightFibrations _).1
    (coherentUnstraighteningFunctor_isRightFibration (ordinaryOppositeAugmentation C) P)

end

end HigherToposTheory.RelativeNerve
