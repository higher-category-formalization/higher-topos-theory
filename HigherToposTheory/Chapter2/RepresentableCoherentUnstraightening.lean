module

public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Coherent unstraightening of enriched Hom diagrams

The actual unstraightening of an enriched Hom presheaf, including after
restriction along an enriched base functor, is isomorphic to the pullback
of the corresponding nerve point slice. The
comparison is induced by evaluating the one-apex correspondence in the
original simplicial category. On all slice probes, its forward Hom maps
are the original maps of the relative cone.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open SimplicialPresheaf.Correspondence (asSCat inclusion old apex)
open SimplicialPresheaf.Transformation (mapValue)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

noncomputable section

variable {B D : SmallSimplicialCategory.{u}} {S X : SSet.{u}}

/-- The enriched presheaf represented by an object, as an input to the
actual coherent unstraightening functor. -/
@[expose] def coherentRepresentableDiagram (a : B) : SimplicialPresheafDiagram B :=
  ⟨enrichedHomPresheaf (𝟙 B) a⟩

private abbrev homRep (i : B ⟶ D) (a : D) := enrichedHomPresheaf i a
private abbrev homEval (i : B ⟶ D) (a : D) := enrichedHomPresheafEvaluation i a

private abbrev relativeMarkedIntoBase (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :=
  {g : coherentRelativeCone p φ ⟶ D // coherentRelativeConeBase p φ ≫ g = i ∧
    g.obj (coherentRelativeConeApex p φ) = a}

set_option backward.isDefEq.respectTransparency false in
private def relativeEvalMarked (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D)
    (g : coherentStraighteningMarkedMaps p φ (homRep i a)) : relativeMarkedIntoBase p φ i a :=
  ⟨g.val ≫ homEval i a, by
    rw [← Category.assoc, g.property.1]
    exact enrichedHomPresheafEvaluation_inclusion i a, by
    change (homEval i a).obj (g.val.obj (coherentRelativeConeApex p φ)) = a
    rw [g.property.2, enrichedHomPresheafEvaluation_apex]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relativeEvalMarked_forward (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D)
    (g : coherentStraighteningMarkedMaps p φ (homRep i a)) (x : B) :
    homMap (relativeEvalMarked p φ i a g).val
      (congrArg (fun k : B ⟶ D ↦ k.obj x) (relativeEvalMarked p φ i a g).property.1)
      (relativeEvalMarked p φ i a g).property.2 = markedMap_forward p φ (homRep i a) g x := by
  have h := homMap_comp (F := g.val) (G := homEval i a) (H := (relativeEvalMarked p φ i a g).val) rfl
    (markedMap_old_obj p φ (homRep i a) g x) g.property.2 rfl rfl
    (congrArg (fun k : B ⟶ D ↦ k.obj x) (relativeEvalMarked p φ i a g).property.1) (relativeEvalMarked p φ i a g).property.2
  change markedMap_forward p φ (homRep i a) g x ≫ 𝟙 _ = _ at h
  rw [Category.comp_id] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem relativeEvalMarked_bijective (p : X ⟶ S) (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    Function.Bijective (relativeEvalMarked p φ i a) := by
  constructor
  · intro f g h
    apply (coherentStraighteningMarkedEquiv p φ (homRep i a)).injective
    apply SimplicialPresheaf.Transformation.ext_mapValue
    intro x
    change mapValue (coherentStraighteningMarkedToTransformation p φ (homRep i a) f) x =
      mapValue (coherentStraighteningMarkedToTransformation p φ (homRep i a) g) x
    rw [markedToTransformation_value, markedToTransformation_value, ← relativeEvalMarked_forward, ← relativeEvalMarked_forward, h]
  · intro g
    let base := coherentRelativeConeBase p φ
    let v := coherentRelativeConeApex p φ
    let hg := g.property.1.trans (Category.id_comp i).symm
    let j := homPresheafCorrespondenceMap (𝟙 B) base i g.val hg v a g.property.2
    have hj : inclusion (coherentStraighteningPresheaf p φ) ≫ j = inclusion (homRep i a) := by
      change inclusion (coherentStraighteningPresheaf p φ) ≫ correspondenceMapAlong (𝟙 B) _ _ = _
      rw [correspondenceMapAlong_inclusion, Category.id_comp]
    let f : coherentStraighteningMarkedMaps p φ (homRep i a) :=
      ⟨coherentStraighteningSection p φ ≫ j, by rw [← Category.assoc, coherentStraighteningSection_base, hj], by
        change j.obj ((coherentStraighteningSection p φ).obj v) = _
        rw [coherentStraighteningSection_apex]
        rfl⟩
    refine ⟨f, Subtype.ext ?_⟩
    change (coherentStraighteningSection p φ ≫ j) ≫ homEval i a = g.val
    rw [Category.assoc, ← homPresheafCorrespondenceMap_evaluation, ← Category.assoc,
      coherentStraighteningSection_evaluation, Category.id_comp]

/-- Unstraightening of the restricted enriched Hom diagram over the given
coherent label. -/
abbrev coherentHomUnstraightening (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) : Over S :=
  (coherentUnstraighteningFunctor φ).obj ⟨enrichedHomPresheaf i a⟩

/-- The actual slice probes of the representable unstraightening and of
the pulled-back point slice correspond, via evaluation on marked cones. -/
def coherentHomUnstraighteningHomEquiv (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) (p : X ⟶ S) :
    (Over.mk p ⟶ coherentHomUnstraightening φ i a) ≃
      (Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a) :=
  (coherentUnstraighteningHomEquiv p φ (inclusion (homRep i a)) (apex (homRep i a))).trans <|
    (Equiv.ofBijective (relativeEvalMarked p φ i a) (relativeEvalMarked_bijective p φ i a)).trans
      (coherentUnstraighteningHomEquiv p φ i a).symm

set_option backward.isDefEq.respectTransparency false in
private theorem relativeRepresentableHomEquiv_naturality {Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) (k : X ⟶ Y) (hk : k ≫ q = p)
    (f : Over.mk q ⟶ coherentHomUnstraightening φ i a) :
    coherentHomUnstraighteningHomEquiv φ i a p ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ f) =
      (Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ coherentHomUnstraighteningHomEquiv φ i a q f := by
  let eP := coherentUnstraighteningHomEquiv p φ i a
  let eQ := coherentUnstraighteningHomEquiv q φ i a
  let rP := coherentUnstraighteningHomEquiv p φ (inclusion (homRep i a)) (apex (homRep i a))
  let rQ := coherentUnstraighteningHomEquiv q φ (inclusion (homRep i a)) (apex (homRep i a))
  apply eP.injective
  apply Subtype.ext
  have hL (g : Over.mk p ⟶ coherentHomUnstraightening φ i a) :
      eP (coherentHomUnstraighteningHomEquiv φ i a p g) = relativeEvalMarked p φ i a (rP g) :=
    eP.apply_symm_apply _
  have hR (g : Over.mk q ⟶ coherentHomUnstraightening φ i a) :
      eQ (coherentHomUnstraighteningHomEquiv φ i a q g) = relativeEvalMarked q φ i a (rQ g) :=
    eQ.apply_symm_apply _
  rw [hL]
  have h := coherentUnstraighteningHomEquiv_naturality k hk φ i a
    (coherentHomUnstraighteningHomEquiv φ i a q f)
  change _ = (eP ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫
    coherentHomUnstraighteningHomEquiv φ i a q f)).val
  rw [h, hR]
  change (rP ((Over.homMk k hk : Over.mk p ⟶ Over.mk q) ≫ f)).val ≫ homEval i a =
    coherentRelativeConeMap k hk φ ≫ (rQ f).val ≫ homEval i a
  rw [coherentUnstraighteningHomEquiv_naturality k hk φ (inclusion (homRep i a)) (apex (homRep i a)) f,
    Category.assoc]

private abbrev homRepresentableIdentity (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    Over.mk (coherentHomUnstraightening φ i a).hom ⟶ coherentHomUnstraightening φ i a :=
  Over.homMk (𝟙 _) (Category.id_comp _)

/-- Evaluation of the one-apex correspondence induces the comparison over
the actual original simplicial base. -/
def coherentHomUnstraighteningComparison (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    coherentHomUnstraightening φ i a ⟶ coherentUnstraightening (φ ≫ i) a :=
  Over.homMk (coherentHomUnstraighteningHomEquiv φ i a _ (homRepresentableIdentity φ i a)).left
    (Over.w _)

/-- On each slice probe, the comparison is the actual evaluation of its
marked relative cone, with the base fixed. -/
theorem coherentHomUnstraighteningComparison_probe (φ : coherentRealization.obj S ⟶ B)
    (i : B ⟶ D) (a : D) (p : X ⟶ S) (m : Over.mk p ⟶ coherentHomUnstraightening φ i a) :
    m ≫ coherentHomUnstraighteningComparison φ i a = coherentHomUnstraighteningHomEquiv φ i a p m := by
  let k : Over.mk p ⟶ Over.mk (coherentHomUnstraightening φ i a).hom := Over.homMk m.left m.w
  have hk : k ≫ homRepresentableIdentity φ i a = m := Over.OverMorphism.ext (Category.comp_id _)
  have h := relativeRepresentableHomEquiv_naturality φ i a m.left m.w (homRepresentableIdentity φ i a)
  change coherentHomUnstraighteningHomEquiv φ i a p (k ≫ homRepresentableIdentity φ i a) = _ at h
  rw [hk] at h
  exact h.symm

instance (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    IsIso (coherentHomUnstraighteningComparison φ i a) := by
  apply isIso_of_yoneda_map_bijective
  intro P
  let U := coherentHomUnstraightening φ i a
  let V := coherentUnstraightening (φ ≫ i) a
  let e : (P ⟶ U) ≃ (P ⟶ V) := (overMkHomEquiv P U).trans <|
    (coherentHomUnstraighteningHomEquiv φ i a P.hom).trans (overMkHomEquiv P V).symm
  have h : ∀ m : P ⟶ U, e m = m ≫ coherentHomUnstraighteningComparison φ i a := by
    intro m
    have h := coherentHomUnstraighteningComparison_probe φ i a P.hom (overMkHomEquiv P U m)
    exact Over.OverMorphism.ext (congrArg Over.Hom.left h.symm)
  exact (funext h) ▸ e.bijective

/-- Unstraightening of the restricted Hom presheaf pulls back the actual
point slice in the target of the enriched base functor. -/
def coherentHomUnstraighteningIso (φ : coherentRealization.obj S ⟶ B) (i : B ⟶ D) (a : D) :
    coherentHomUnstraightening φ i a ≅ coherentUnstraightening (φ ≫ i) a :=
  asIso (coherentHomUnstraighteningComparison φ i a)

/-- Unstraightening of the representable enriched diagram over the given coherent label. -/
abbrev coherentRepresentableUnstraightening (φ : coherentRealization.obj S ⟶ B) (a : B) : Over S :=
  (coherentUnstraighteningFunctor φ).obj (coherentRepresentableDiagram a)

/-- Slice probes correspond by evaluation on the actual relative cone. -/
def coherentRepresentableUnstraighteningHomEquiv (φ : coherentRealization.obj S ⟶ B) (a : B)
    (p : X ⟶ S) :
    (Over.mk p ⟶ coherentRepresentableUnstraightening φ a) ≃
      (Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 B) a) :=
  coherentHomUnstraighteningHomEquiv φ (𝟙 B) a p

/-- Evaluation of the representable correspondence gives the comparison over the base. -/
def coherentRepresentableUnstraighteningComparison (φ : coherentRealization.obj S ⟶ B) (a : B) :
    coherentRepresentableUnstraightening φ a ⟶ coherentUnstraightening (φ ≫ 𝟙 B) a :=
  coherentHomUnstraighteningComparison φ (𝟙 B) a

/-- The representable comparison evaluates each marked slice probe. -/
theorem coherentRepresentableUnstraighteningComparison_probe (φ : coherentRealization.obj S ⟶ B)
    (a : B) (p : X ⟶ S) (m : Over.mk p ⟶ coherentRepresentableUnstraightening φ a) :
    m ≫ coherentRepresentableUnstraighteningComparison φ a =
      coherentRepresentableUnstraighteningHomEquiv φ a p m :=
  coherentHomUnstraighteningComparison_probe φ (𝟙 B) a p m

instance (φ : coherentRealization.obj S ⟶ B) (a : B) :
    IsIso (coherentRepresentableUnstraighteningComparison φ a) :=
  inferInstanceAs (IsIso (coherentHomUnstraighteningComparison φ (𝟙 B) a))

/-- The unstraightening of a representable presheaf is the actual
pullback of the coherent nerve point slice over the original base. -/
def coherentRepresentableUnstraighteningIso (φ : coherentRealization.obj S ⟶ B) (a : B) :
    coherentRepresentableUnstraightening φ a ≅ coherentUnstraightening φ a :=
  coherentHomUnstraighteningIso φ (𝟙 B) a ≪≫
    eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))

end

end HigherToposTheory
