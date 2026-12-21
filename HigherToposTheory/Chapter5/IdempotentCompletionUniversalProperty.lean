module

public import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
public import HigherToposTheory.Chapter5.IdempotentCompletionKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
import all HigherToposTheory.Chapter4.RetractInnerAnodyne
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import all HigherToposTheory.Chapter5.Presheaves
import Mathlib.CategoryTheory.ShrinkYoneda
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# The universal property of idempotent completion

[HTT Proposition 5.1.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=341)
(April 2017, printed pp. 323–324). Lemma 5.1.4.8 extends a diagram after
postcomposition with the printed Yoneda embedding. The pointwise comma shapes
are small in the original universe, and retract closure puts the extension
in the essential image. Lemma 5.1.4.7 then makes every functor a pointwise
extension of its own restriction. Proposition 4.3.2.15 gives the trivial
fibration on the full inclusion, and the full vertex image compares that
restriction with precomposition by the given functor.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift_fst_assoc)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
  (Idem WalkingIdempotent simplicialJoinStdIso functionSpaceDiagramPoint sectionSpace sectionSpaceRestriction exists_extension_of_functionSpaceIsoClass_eq
    fullyFaithfulSSetULift quasicategory_ulift_iff uncurry_functionSpaceDiagramPoint)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private theorem terminal_pointwise_iff {B E : SSet.{u}} [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F : B ⟶ E) :
    IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F)
      (terminal.from E) (terminal.from B) F ↔ FullInclusionKanExtension.IsPointwiseLeftKan P F := by
  have h (x : B _⦋0⦌) : PointwiseKanExtension.IsRelativeColimitDiagram (terminal.from E)
        (inducedCommaCone P F x) ↔ IsColimitDiagram (inducedCommaCone P F x) := by
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
  exact ⟨fun H x ↦ (h x).1 (H.pointwise x),
    fun H ↦ ⟨rfl, terminal.hom_ext _ _, fun x ↦ (h x).2 (H x)⟩⟩

private theorem trivialKanFibrations_pre_of_extensions {B E : SSet.{u}}
    [B.Quasicategory] [E.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (hB : IsIdempotentComplete B)
    (hdense : ∀ y : B _⦋0⦌, ∃ x : (fullSubcategory B P : SSet.{u}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((fullSubcategory B P).ι.app (op ⦋0⦌) x))))
    (hExtend : ∀ g : (fullSubcategory B P : SSet.{u}) ⟶ E,
      ∃ F : B ⟶ E, (fullSubcategory B P).ι ≫ F = g) :
    trivialKanFibrations ((pre (fullSubcategory B P).ι).app E) := by
  let i := (fullSubcategory B P).ι
  let p := terminal.from E
  let G := terminal.from B
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from E).1 inferInstance
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩
  have hAll (F : B ⟶ E) :
      IsPointwiseRelativeLeftKanExtension P (i ≫ F) p G F :=
    (terminal_pointwise_iff P F).2 (isPointwiseLeftKan_of_idempotentCompletion P F hB hdense)
  have hExt : HasPointwiseExtensions P p G := by
    intro g _
    obtain ⟨F, hF⟩ := hExtend g
    exact ⟨F, hF ▸ hAll F⟩
  have hTop : pointwiseExtensions P p G = ⊤ := by
    apply top_unique
    intro d x _
    apply (mem_fullSubcategory_obj (pointwiseExtensionObjects P p G) x).2
    intro v
    exact hAll (strictSectionVertexEquiv p G ((sectionSpace p G).map v.op x)).val
  let a := Subcomplex.eqToIso hTop ≪≫ Subcomplex.topIso (sectionSpace p G)
  let b := commaColimitDiagramsIso P p G hExt
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := E) G
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := E) (i ≫ G)
  apply (trivialKanFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (a ≪≫ e) (b ≪≫ e₀) ?_)).1 (trivialKanFibrations_pointwiseRestriction P p G hp)
  symm
  change pointwiseRestriction P p G ≫ b.hom ≫ e₀.hom =
    (pointwiseExtensions P p G).ι ≫ e.hom ≫ (pre i).app E
  rw [← Category.assoc, show b.hom = (commaColimitDiagrams P p G).ι from rfl,
    pointwiseRestriction_ι, Category.assoc]
  congr 1
  change sectionSpaceRestriction i p G ≫
      pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint (i ≫ G)) =
    pullback.fst ((ihom _).map p) (functionSpaceDiagramPoint G) ≫ (pre i).app E
  rw [sectionSpaceRestriction, pullback.lift_fst]

private theorem isCategoricalEquivalence_pre_of_trivial {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f)
    (h : trivialKanFibrations ((pre (fullVertexImage f).ι).app E)) :
    SimplicialMap.IsCategoricalEquivalence ((pre f).app E) := by
  have hq := ((isCategoricalEquivalence_toFullVertexImage_iff f).2 hf).functorSimplicialSet_precomp E
  have hi := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸ h))
  rw [← toFullVertexImage_ι f, pre_map, NatTrans.comp_app]
  exact hi.comp hq

private theorem extends_of_postcomp_equivalence {K L X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (i : K ⟶ L) [Mono i] {q : X ⟶ Y}
    (hq : SimplicialMap.IsCategoricalEquivalence q) (g : K ⟶ X) (H : L ⟶ Y)
    (hH : i ≫ H = g ≫ q) : ∃ F : L ⟶ X, i ≫ F = g := by
  obtain ⟨z, hz⟩ := ((categoricalEquivalences_iff_postcomposition q).1
    hq.categoricalEquivalences L).surjective (functionSpaceIsoClass H)
  obtain ⟨F, rfl⟩ := functionSpaceIsoClass_surjective L X z
  rw [post_functionSpaceIsoClass] at hz
  apply exists_extension_of_functionSpaceIsoClass_eq i F g
  apply ((categoricalEquivalences_iff_postcomposition q).1 hq.categoricalEquivalences K).injective
  rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, Category.assoc,
    ← pre_functionSpaceIsoClass, hz, pre_functionSpaceIsoClass, hH]

private theorem idempotentComplete_of_equivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] {q : X ⟶ Y}
    (hq : SimplicialMap.IsCategoricalEquivalence q) (hX : IsIdempotentComplete X) :
    IsIdempotentComplete Y := by
  intro I
  obtain ⟨z, hz⟩ := ((categoricalEquivalences_iff_postcomposition q).1
    hq.categoricalEquivalences Idem).surjective (functionSpaceIsoClass I)
  obtain ⟨J, rfl⟩ := functionSpaceIsoClass_surjective Idem X z
  rw [post_functionSpaceIsoClass] at hz
  obtain ⟨R, hR⟩ := hX J
  apply exists_extension_of_functionSpaceIsoClass_eq idemToIdemPlus (R ≫ q) I
  rw [← Category.assoc, hR]
  exact hz

private theorem toEssentialImage_isCategoricalEquivalence {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (j : X ⟶ Y) (hj : SimplicialMap.IsFullyFaithful j) :
    SimplicialMap.IsCategoricalEquivalence (toEssentialImage j) := by
  let q := toEssentialImage j
  let i := (essentialImageSubcategory j).ι
  have hq : q ≫ i = j := toEssentialImage_ι j
  have hi := isFullyFaithful_fullSubcategory_ι (essentialImageProperty j)
  have hqFF : SimplicialMap.IsFullyFaithful q := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap] at hj ⊢
    intro x y
    let a := LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y
    let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap i (q.app _ x) (q.app _ y)
    let : IsIso b := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (q.app (op ⦋0⦌) x)
      (q.app (op ⦋0⦌) y)
    let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
      (i.app (op ⦋0⦌) (q.app (op ⦋0⦌) x)) (i.app (op ⦋0⦌) (q.app (op ⦋0⦌) y))
    apply (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    apply categoricalEquivalences.of_postcomp a b (categoricalEquivalences.of_isIso b)
    have hComp : ∀ x y, categoricalEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (q ≫ i) x y) := hq.symm ▸
      fun x y ↦ by
        let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
        let := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
          (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
        exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 (hj x y)
    change categoricalEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap i (q.app _ x) (q.app _ y))
    rw [← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact hComp x y
  refine (SimplicialMap.isGeometricEquivalence_iff q).2 ⟨hqFF, ⟨?_⟩⟩
  obtain ⟨hiFF⟩ := hi.ordinary
  intro z
  induction z using HomotopyCategory.rec with
  | mk z =>
    obtain ⟨x, ⟨e⟩⟩ := (mem_fullSubcategory_obj_zero (essentialImageProperty j) _).1 z.property
    have hc : mapHomotopyCategory q ⋙ mapHomotopyCategory i = mapHomotopyCategory j :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp q i).symm).trans
        (congrArg mapHomotopyCategory hq)
    exact ⟨x, ⟨hiFF.preimageIso (eqToIso (Functor.congr_obj hc x) ≪≫ e)⟩⟩

private theorem eval_functionSpaceVertex {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (evalAtVertex x B).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f) = f.app (op ⦋0⦌) x := by
  have h : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst _ _ ≫ f := by
    have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h₀, Category.id_comp] using uncurry_functionSpaceDiagramPoint f Δ[0]
  rw [← Equiv.apply_symm_apply SSet.yonedaEquiv (functionSpaceVertexEquiv A B f),
    ← SSet.yonedaEquiv_comp, comp_evalAtVertex, h, lift_fst_assoc, SSet.const_comp,
    SSet.yonedaEquiv_const]

private theorem split_vertices_iso {X : SSet.{u}} [X.Quasicategory]
    (R S : StrongRetractionDiagram X) (h : idemToIdemPlus ≫ R = idemToIdemPlus ≫ S) :
    Nonempty (HomotopyCategory.mk (R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)) ≅
      HomotopyCategory.mk (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y))) := by
  let f := strongRetractionToEffectiveIdempotent X
  let r : strongRetractionCategory X _⦋0⦌ := functionSpaceVertexEquiv IdemPlus X R
  let s : strongRetractionCategory X _⦋0⦌ := functionSpaceVertexEquiv IdemPlus X S
  have hv (T : StrongRetractionDiagram X) :
      (f.app (op ⦋0⦌) (functionSpaceVertexEquiv IdemPlus X T)).val =
        functionSpaceVertexEquiv Idem X (idemToIdemPlus ≫ T) := by
    change ((f ≫ (effectiveIdempotentCategory X).ι).app (op ⦋0⦌)
      (functionSpaceVertexEquiv IdemPlus X T)) = _
    rw [strongRetractionToEffectiveIdempotent_ι]
    exact functionSpaceVertexEquiv_pre _ _
  have hf : SimplicialMap.IsCategoricalEquivalence f :=
    .of_categoricalEquivalences _ (categoricalEquivalence_of_rlp_monomorphisms
      (trivialKanFibrations_eq_rlp_monomorphisms ▸
        trivialKanFibrations_strongRetractionToEffectiveIdempotent X))
  let := hf.isEquivalence_mapHomotopyCategory
  have hrs : f.app (op ⦋0⦌) r = f.app (op ⦋0⦌) s := Subtype.ext
    ((hv R).trans ((congrArg (functionSpaceVertexEquiv Idem X) h).trans (hv S).symm))
  have hm : (mapHomotopyCategory f).obj (HomotopyCategory.mk r) =
      (mapHomotopyCategory f).obj (HomotopyCategory.mk s) := by
    rw [mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk, hrs]
  let e := (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory f)).preimageIso (eqToIso hm)
  let eval := evalAtVertex (nerveVertex WalkingRetract.Y : IdemPlus.{u} _⦋0⦌) X
  have he := (mapHomotopyCategory eval).mapIso e
  change HomotopyCategory.mk (eval.app (op ⦋0⦌) r) ≅
    HomotopyCategory.mk (eval.app (op ⦋0⦌) s) at he
  rw [show eval.app (op ⦋0⦌) r = _ from eval_functionSpaceVertex R _,
    show eval.app (op ⦋0⦌) s = _ from eval_functionSpaceVertex S _] at he
  exact ⟨he⟩

private theorem exists_strongRetraction_with_vertices {X : SSet.{u}} [X.Quasicategory]
    {y x : X _⦋0⦌} (ρ : Retract (HomotopyCategory.mk y) (HomotopyCategory.mk x)) :
    ∃ R : StrongRetractionDiagram X,
      R.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y) = y ∧
      R.app (op ⦋0⦌) (nerveVertex WalkingRetract.X) = x := by
  obtain ⟨W, hy, hx, _, _⟩ := exists_weakRetractionDiagram_of_retract ρ
  obtain ⟨R, hR⟩ := exists_strongRetractionDiagram_extending W
  exact ⟨R,
    (ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌))
      (⟨nerveVertex WalkingRetract.Y, nerveVertex_Y_mem_ret⟩ : Ret.{u} _⦋0⦌)).trans hy,
    (ConcreteCategory.congr_hom (congr_app hR (op ⦋0⦌))
      (⟨nerveVertex WalkingRetract.X, nerveVertex_X_mem_ret⟩ : Ret.{u} _⦋0⦌)).trans hx⟩

private theorem essentialImage_of_retract {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (j : X ⟶ Y) (hj : SimplicialMap.IsFullyFaithful j) (hX : IsIdempotentComplete X)
    {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (ρ : Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (j.app (op ⦋0⦌) x))) :
    essentialImageProperty j (HomotopyCategory.mk y) := by
  obtain ⟨R, hYv, hXv⟩ := exists_strongRetraction_with_vertices ρ
  let P := essentialImageProperty j
  let i := (essentialImageSubcategory j).ι
  let I := idemToIdemPlus ≫ R
  have hRun : Subcomplex.range I ≤ essentialImageSubcategory j := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : idemToIdemPlus.app (op ⦋0⦌) v = (nerveVertex WalkingRetract.X : IdemPlus.{u} _⦋0⦌) := by
      apply nerveEquiv.injective
      rfl
    change P (HomotopyCategory.mk (R.app (op ⦋0⦌) (idemToIdemPlus.app (op ⦋0⦌) v)))
    rw [hv, hXv]
    exact ⟨HomotopyCategory.mk x, ⟨Iso.refl _⟩⟩
  let I' := Subcomplex.lift I hRun
  obtain ⟨S, hS⟩ := idempotentComplete_of_equivalence
    (toEssentialImage_isCategoricalEquivalence j hj) hX I'
  have hs : idemToIdemPlus ≫ (S ≫ i) = idemToIdemPlus ≫ R := by
    rw [← Category.assoc, hS]
    exact Subcomplex.lift_ι _ _
  obtain ⟨e⟩ := split_vertices_iso (S ≫ i) R hs
  have hm := (mem_fullSubcategory_obj_zero P _).1
    (S.app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).property
  rw [hYv] at e
  exact Functor.essImage.ofIso e hm

private abbrev U := SSet.uliftFunctor.{u + 1, u}

private def liftIdemFunctor : WalkingIdempotent.{u} ⥤ WalkingIdempotent.{v} where
  obj _ := SingleObj.star _
  map f := ULift.up f.down
  map_id _ := rfl
  map_comp _ _ := rfl

private def liftRetractFunctor : @CategoryTheory.Functor WalkingRetract WalkingRetract.instCategory.{u}
    WalkingRetract WalkingRetract.instCategory.{v} where
  obj x := x
  map {x y} f := match x, y with
    | .X, .X => ULift.up f.down
    | .X, .Y => PUnit.unit
    | .Y, .X => PUnit.unit
    | .Y, .Y => PUnit.unit
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by cases x <;> cases y <;> cases z <;> rfl

private def liftIdem : U.obj Idem ⟶ Idem.{u + 1} where
  app d := TypeCat.ofHom fun x ↦ x.down ⋙ liftIdemFunctor
  naturality := by intros; rfl

private def liftIdemPlus : U.obj IdemPlus ⟶ IdemPlus.{u + 1} where
  app d := TypeCat.ofHom fun x ↦ x.down ⋙ liftRetractFunctor
  naturality := by intros; rfl

private instance : Epi liftIdem.{u} := by
  rw [NatTrans.epi_iff_epi_app]
  intro d
  apply (epi_iff_surjective _).2
  intro x
  exact ⟨ULift.up (x ⋙ liftIdemFunctor.{u+1,u}), rfl⟩

private theorem liftIdem_comm :
    U.map idemToIdemPlus.{u} ≫ liftIdemPlus = liftIdem ≫ idemToIdemPlus.{u + 1} := rfl

private theorem liftRetractFunctor_comp :
    liftRetractFunctor.{u,v} ⋙ liftRetractFunctor.{v,u} =
      @CategoryTheory.Functor.id WalkingRetract WalkingRetract.instCategory.{u} := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  change liftRetractFunctor.{v,u}.map (liftRetractFunctor.{u,v}.map f) = 𝟙 _ ≫ f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  cases x <;> cases y <;> rfl

private instance : IsIso liftIdemPlus.{u} :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun d ↦ (isIso_iff_bijective _).2 (by
    let lower (b : IdemPlus.{u+1}.obj d) : (U.obj IdemPlus.{u}).obj d :=
      ULift.up (b ⋙ liftRetractFunctor.{u+1,u})
    have hl : Function.LeftInverse lower (liftIdemPlus.app d) := by
      intro a
      apply ULift.ext
      change (a.down ⋙ liftRetractFunctor.{u,u+1}) ⋙ liftRetractFunctor.{u+1,u} = a.down
      exact (congrArg (fun k ↦ a.down ⋙ k) liftRetractFunctor_comp.{u,u+1}).trans
        (CategoryTheory.Functor.comp_id _)
    have hr : Function.RightInverse lower (liftIdemPlus.app d) := by
      intro b
      change (b ⋙ liftRetractFunctor.{u+1,u}) ⋙ liftRetractFunctor.{u,u+1} = b
      exact (congrArg (fun k ↦ b ⋙ k) liftRetractFunctor_comp.{u+1,u}).trans
        (CategoryTheory.Functor.comp_id _)
    exact ⟨hl.injective, hr.surjective⟩))

private theorem idempotentComplete_ulift {E : SSet.{u}} (hE : IsIdempotentComplete E) :
    IsIdempotentComplete (U.obj E) := by
  intro I
  let ff := fullyFaithfulSSetULift.{u, u+1}
  let I₀ := ff.preimage (liftIdem ≫ I)
  obtain ⟨R, hR⟩ := hE I₀
  refine ⟨inv liftIdemPlus ≫ U.map R, ?_⟩
  have hh : liftIdem ≫ idemToIdemPlus.{u+1} ≫ inv liftIdemPlus =
      U.map idemToIdemPlus.{u} := by
    rw [← Category.assoc, ← liftIdem_comm, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  apply (cancel_epi liftIdem).1
  calc
    liftIdem ≫ idemToIdemPlus ≫ inv liftIdemPlus ≫ U.map R =
        (liftIdem ≫ idemToIdemPlus ≫ inv liftIdemPlus) ≫ U.map R := by simp only [Category.assoc]
    _ = liftIdem ≫ I := by rw [hh, ← Functor.map_comp, hR, ff.map_preimage]

private def liftedProperty {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    ObjectProperty (U.obj B).HomotopyCategory :=
  fun x ↦ P (HomotopyCategory.mk (HomotopyCategory.objEquiv x).down)

private def liftedFullSubcategoryIso {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    U.obj (fullSubcategory B P : SSet.{u}) ≅ (fullSubcategory (U.obj B) (liftedProperty P) : SSet.{u+1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

private theorem liftedFullSubcategoryIso_ι {B : SSet.{u}} (P : ObjectProperty B.HomotopyCategory) :
    (liftedFullSubcategoryIso P).hom ≫ (fullSubcategory (U.obj B) (liftedProperty P)).ι =
      U.map (fullSubcategory B P).ι := rfl

-- A simplex of the comma object is determined by a simplex in the source
-- and the joined simplex in the ambient category, of one higher dimension.
private theorem small_liftedComma {B : SSet.{u}} (P : ObjectProperty (U.obj B).HomotopyCategory)
    (x : (U.obj B) _⦋0⦌) : FunctorToTypes.Small.{u} (commaLink P x) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let i := (fullSubcategory (U.obj B) P).ι
    let σ := SSet.yonedaEquiv.symm x
    let p := simplicialOvercategoryProjection σ
    let e := simplicialOvercategoryHomEquiv σ (Δ[n] : SSet.{u+1})
    let j := simplicialJoinStdIso.{u+1} n 0
    let : Small.{u} ((fullSubcategory (U.obj B) P : SSet.{u+1}) _⦋n⦌) :=
      small_of_injective (f := fun z ↦ z.val.down) (fun _ _ h ↦ Subtype.ext (ULift.ext h))
    let : Small.{u} ((U.obj B) _⦋n + 0 + 1⦌) :=
      small_ulift (B _⦋n + 0 + 1⦌)
    refine small_of_injective (f := fun (z : (commaLink P x) _⦋n⦌) ↦
      (SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z ≫ pullback.fst p i)).val),
        (pullback.snd p i).app (op ⦋n⦌) z)) ?_
    intro a b h
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply e.injective
      apply Subtype.ext
      exact (cancel_epi j.inv).1 (SSet.yonedaEquiv.injective (congrArg Prod.fst h))
    · apply SSet.yonedaEquiv.injective
      simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using congrArg Prod.snd h

private theorem exists_presheaf_pointwiseLeftKan {B E : SSet.{u}} [(U.obj B).Quasicategory]
    (P : ObjectProperty (U.obj B).HomotopyCategory)
    (g : (fullSubcategory (U.obj B) P : SSet.{u+1}) ⟶ presheaves E) :
    ∃ F : U.obj B ⟶ presheaves E, (fullSubcategory (U.obj B) P).ι ≫ F = g ∧
      FullInclusionKanExtension.IsPointwiseLeftKan P F := by
  let p := terminal.from (presheaves E)
  let G := terminal.from (U.obj B)
  let : (⊤_ SSet.{u+1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from (presheaves E)).1 inferInstance
  have hCol : HasRelativeCommaColimits P g p G := by
    intro x
    let : FunctorToTypes.Small.{u} (commaLink P x) := small_liftedComma P x
    obtain ⟨c, hc, hcol⟩ := exists_colimitDiagram_functorSpaces
      (linkProjection (fullSubcategory (U.obj B) P).ι (SSet.yonedaEquiv.symm x) ≫ g)
    let c' : simplicialJoin (commaLink P x) (Δ[0] : SSet.{u+1}) ⟶ presheaves E := c
    refine ⟨c', hc, terminal.hom_ext _ _, ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
      ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
    exact hcol
  obtain ⟨F, hF⟩ := (exists_pointwiseRelativeLeftKanExtension_iff P g p G hp
    (terminal.hom_ext _ _)).2 hCol
  exact ⟨F, hF.prefix_eq, (terminal_pointwise_iff P F).1 (hF.prefix_eq.symm ▸ hF)⟩

private theorem map_ulift_retract {B : SSet.{u}} [B.Quasicategory]
    {Z : SSet.{u+1}} (F : U.obj B ⟶ Z) {b a : B _⦋0⦌}
    (ρ : Retract (HomotopyCategory.mk b) (HomotopyCategory.mk a)) :
    Nonempty (Retract (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up b)))
      (HomotopyCategory.mk (F.app (op ⦋0⦌) (ULift.up a)))) := by
  obtain ⟨R, hBt, hAt⟩ := exists_strongRetraction_with_vertices ρ
  let S : WeakRetractionDiagram Z := Ret.{u+1}.ι ≫ inv liftIdemPlus ≫ U.map R ≫ F
  have vertex (t : WalkingRetract) : liftIdemPlus.app (op ⦋0⦌) (ULift.up (nerveVertex t)) =
      (nerveVertex t : IdemPlus.{u+1} _⦋0⦌) :=
    ComposableArrows.ext₀ rfl
  have hInv (t : WalkingRetract) :
      (inv liftIdemPlus.{u}).app (op ⦋0⦌) (nerveVertex t) = ULift.up (nerveVertex t) := by
    rw [← vertex]
    exact ConcreteCategory.congr_hom
      (congr_app (IsIso.hom_inv_id liftIdemPlus.{u}) (op ⦋0⦌)) _
  have hB : S.objY = F.app (op ⦋0⦌) (ULift.up b) := by
    change F.app (op ⦋0⦌) (ULift.up (R.app (op ⦋0⦌)
      ((inv liftIdemPlus.{u}).app (op ⦋0⦌) (nerveVertex WalkingRetract.Y)).down)) = _
    rw [hInv, ULift.down_up, hBt]
  have hA : S.objX = F.app (op ⦋0⦌) (ULift.up a) := by
    change F.app (op ⦋0⦌) (ULift.up (R.app (op ⦋0⦌)
      ((inv liftIdemPlus.{u}).app (op ⦋0⦌) (nerveVertex WalkingRetract.X)).down)) = _
    rw [hInv, ULift.down_up, hAt]
  exact ⟨hB ▸ hA ▸ S.retractInHomotopyCategory⟩

/-- **HTT Lemma 5.1.4.8.** A functor on the full subcategory extends along
the original inclusion into an idempotent-complete target. Retract density
alone suffices on the domain side. -/
theorem exists_extension_of_idempotentCompletion {B E : SSet.{u}}
    [B.Quasicategory] [E.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (hE : IsIdempotentComplete E)
    (hdense : ∀ y : B _⦋0⦌, ∃ x : (fullSubcategory B P : SSet.{u}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((fullSubcategory B P).ι.app (op ⦋0⦌) x))))
    (g : (fullSubcategory B P : SSet.{u}) ⟶ E) :
    ∃ F : B ⟶ E, (fullSubcategory B P).ι ≫ F = g := by
  let Q := liftedProperty P
  let a := liftedFullSubcategoryIso P
  let i := (fullSubcategory (U.obj B) Q).ι
  let j : U.obj E ⟶ presheaves E := printedYonedaEmbedding E
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let : (U.obj E).Quasicategory := (quasicategory_ulift_iff E).2 inferInstance
  have hj := printedYonedaEmbedding_isFullyFaithful E
  obtain ⟨H, hH, _⟩ := exists_presheaf_pointwiseLeftKan Q (a.inv ≫ U.map g ≫ j)
  have hRange : Subcomplex.range H ≤ essentialImageSubcategory j := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨y⟩
    obtain ⟨x, ⟨ρ⟩⟩ := hdense y
    have hHx : H.app (op ⦋0⦌) (ULift.up ((fullSubcategory B P).ι.app (op ⦋0⦌) x)) =
        j.app (op ⦋0⦌) (ULift.up (g.app (op ⦋0⦌) x)) := by
      have h := congrArg (a.hom ≫ ·) hH
      rw [← Category.assoc, liftedFullSubcategoryIso_ι, Iso.hom_inv_id_assoc] at h
      let x' : (U.obj (fullSubcategory B P : SSet.{u})) _⦋0⦌ := ULift.up x
      exact ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x'
    obtain ⟨r⟩ := map_ulift_retract H ρ
    rw [hHx] at r
    exact essentialImage_of_retract j hj (idempotentComplete_ulift hE) r
  let H' := Subcomplex.lift H hRange
  have hH' : i ≫ H' = (a.inv ≫ U.map g) ≫ toEssentialImage j := by
    apply (cancel_mono (essentialImageSubcategory j).ι).1
    rw [Category.assoc, show H' ≫ (essentialImageSubcategory j).ι = H from Subcomplex.lift_ι _ _,
      Category.assoc, toEssentialImage_ι]
    exact hH
  obtain ⟨F, hF⟩ := extends_of_postcomp_equivalence i (toEssentialImage_isCategoricalEquivalence j hj)
    (a.inv ≫ U.map g) H' hH'
  let ff := fullyFaithfulSSetULift.{u, u+1}
  refine ⟨ff.preimage F, ff.map_injective ?_⟩
  rw [Functor.map_comp, ff.map_preimage, ← liftedFullSubcategoryIso_ι, Category.assoc, hF,
    Iso.hom_inv_id_assoc]

/-- On the actual full subcategory, the universal restriction is a trivial Kan fibration. -/
theorem trivialKanFibrations_pre_idempotentCompletion {B E : SSet.{u}}
    [B.Quasicategory] [E.Quasicategory] (P : ObjectProperty B.HomotopyCategory)
    (hB : IsIdempotentComplete B) (hE : IsIdempotentComplete E)
    (hdense : ∀ y : B _⦋0⦌, ∃ x : (fullSubcategory B P : SSet.{u}) _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y)
        (HomotopyCategory.mk ((fullSubcategory B P).ι.app (op ⦋0⦌) x)))) :
    trivialKanFibrations ((pre (fullSubcategory B P).ι).app E) :=
  trivialKanFibrations_pre_of_extensions P hB hdense (exists_extension_of_idempotentCompletion P hE hdense)

/-- **HTT Proposition 5.1.4.9.** Precomposition by the given functor
exhibiting `D` as the idempotent completion of `C` is a categorical equivalence
of functor quasicategories into every idempotent-complete target. -/
theorem isCategoricalEquivalence_pre_idempotentCompletion {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory] (f : C ⟶ D)
    (hf : SimplicialMap.IsFullyFaithful f) (hD : IsIdempotentComplete D) (hE : IsIdempotentComplete E)
    (hdense : ∀ y : D _⦋0⦌, ∃ x : C _⦋0⦌, Nonempty
      (Retract (HomotopyCategory.mk y) (HomotopyCategory.mk (f.app (op ⦋0⦌) x)))) :
    SimplicialMap.IsCategoricalEquivalence ((pre f).app E) := by
  apply isCategoricalEquivalence_pre_of_trivial f hf
  apply trivialKanFibrations_pre_idempotentCompletion _ hD hE
  intro y
  obtain ⟨x, hx⟩ := hdense y
  refine ⟨(toFullVertexImage f).app (op ⦋0⦌) x, ?_⟩
  have h := ConcreteCategory.congr_hom (congr_app (toFullVertexImage_ι f) (op ⦋0⦌)) x
  exact h.symm ▸ hx

end

end HigherToposTheory
