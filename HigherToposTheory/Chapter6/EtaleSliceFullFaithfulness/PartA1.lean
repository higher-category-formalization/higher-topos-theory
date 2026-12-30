module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.Base
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.ArrowEndpointFamilies
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits HomotopicalAlgebra
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 4c-2: Fiberwise evaluation equivalence `fiberPsi_homotopyInverse` -/

section FiberPsi

private theorem isInverseImageFunctor_iff_of_areHomotopic {A B : SSet.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A) [B.Quasicategory] {f g : A ⟶ B} (h : AreHomotopic f g) :
    IsInverseImageFunctor f ↔ IsInverseImageFunctor g := by
  have := hA.quasicategory_ambient
  exact and_congr (preservesSmallColimits_iff_of_areHomotopic h)
    (LeftExactInfinityCategories.isLeftExact_iff_of_areHomotopic hA.admitsFiniteColimits_op h)

private theorem isFinal_app_iff_of_areHomotopic {A B : SSet.{u + 1}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) (a : A _⦋0⦌) :
    IsFinal B (f.app (op ⦋0⦌) a) ↔ IsFinal B (g.app (op ⦋0⦌) a) := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)
  obtain ⟨K, hK0, hK1, hKIso⟩ := exists_edge_of_coherentCylinder_app H h₀ h₁
  have hIso := hKIso a
  have hStr : ∀ {x y : B _⦋0⦌} (e : Edge x y), IsIso (homMk e) → (IsFinal B x ↔ IsFinal B y) := by
    intro x y e he
    let i : HomotopyCategory.mk x ≅ HomotopyCategory.mk y := asIso (homMk e)
    exact ⟨fun hx ↦ isFinal_of_nonempty_iso hx ⟨i⟩, fun hy ↦ isFinal_of_nonempty_iso hy ⟨i.symm⟩⟩
  exact hStr _ hIso

/-- Helper: `Δ[0]` as a `SmallQuasicategory.{u + 1}`. -/
private abbrev qcPoint : SmallQuasicategory.{u + 1} := ⟨(Δ[0] : SSet.{u + 1}), inferInstance⟩

/-- Helper: `Δ[1]` as a `SmallQuasicategory.{u + 1}`. -/
private abbrev qcArrow : SmallQuasicategory.{u + 1} := ⟨(Δ[1] : SSet.{u + 1}), inferInstance⟩

/-- `pre (SSet.const U') ≫ pointCotensorNatIso.hom` is `evalAtVertex U'`. -/
private theorem pre_const_comp_pointCotensorNatIso {X Z : SSet.{u + 1}} (U' : X _⦋0⦌) :
    (pre (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X)).app Z ≫ pointCotensorNatIso.hom.app Z =
      evalAtVertex U' Z := by
  have h1 : (pre (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X)).app Z ≫
      evalAtVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) Z = evalAtVertex U' Z := by
    have hPre : uncurry ((pre (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X)).app Z) =
        ((SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X) ▷ ((ihom X).obj Z)) ≫ (ihom.ev X).app Z := by
      rw [← Category.id_comp ((pre (SSet.const U')).app Z), uncurry_pre_app, uncurry_id_eq_ev]
    rw [comp_evalAtVertex, hPre, ← Category.id_comp (evalAtVertex U' Z),
      comp_evalAtVertex, uncurry_id_eq_ev, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev X).app Z) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  refine (congrArg ((pre (SSet.const U' : (Δ[0] : SSet.{u + 1}) ⟶ X)).app Z ≫ ·) ?_).trans h1
  exact pointCotensorNatIso_hom_app Z

/-- `pre (stdSimplex.δ 0) ≫ pointCotensorNatIso.hom` is `arrowEndpoint Z 1`. -/
private theorem pre_δ_zero_comp_pointCotensorNatIso (Z : SSet.{u + 1}) :
    (pre (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1])).app Z ≫
        pointCotensorNatIso.hom.app Z =
      arrowEndpoint Z 1 := by
  have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply stdSimplex.obj₀Equiv.injective; rfl
  rw [hδ, pre_const_comp_pointCotensorNatIso]
  change lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z =
    leftCylinderEndpoint (1 : Fin 2) _ ≫ (ihom.ev Δ[1]).app Z
  refine congrArg (· ≫ (ihom.ev Δ[1]).app Z) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [leftCylinderEndpoint]
  · simp [leftCylinderEndpoint]

private theorem nerveMap_comp_eq {C D E : Type v} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    nerveMap F ≫ nerveMap G = nerveMap (F ⋙ G) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl

/-- `lPosetInclU ≫ nerveMap lPosetToSq ≫ sqDiagram` is literally `edgePosetDiagram (SSet.const U')`. -/
private theorem sqDiagram_restrict_U {X C_U : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    lPosetInclU.{u + 2} ≫ nerveMap lPosetToSq.{u + 2}.monotone.functor ≫
        sqDiagram p_U U' δ_U =
      edgePosetDiagram (A := qcPoint.{u}) (B := X) (SSet.const U') := by
  dsimp only [lPosetInclU, sqDiagram, edgePosetDiagram]
  rw [Category.assoc, ← Category.assoc (nerveMap _),
    nerveMap_comp_eq, ← Category.assoc (nerveMap _), nerveMap_comp_eq]
  congr 1; refine congrArg (· ≫ _) (congrArg nerveMap ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · rcases i with ⟨i⟩; fin_cases i <;> rfl
  · rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
    fin_cases i <;> fin_cases j
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

/-- `lPosetInclD ≫ nerveMap lPosetToSq ≫ sqDiagram` is literally `edgePosetDiagram (stdSimplex.δ 0)`. -/
private theorem sqDiagram_restrict_D {X C_U : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    lPosetInclD.{u + 2} ≫ nerveMap lPosetToSq.{u + 2}.monotone.functor ≫
        sqDiagram p_U U' δ_U =
      edgePosetDiagram (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)) := by
  dsimp only [lPosetInclD, sqDiagram, edgePosetDiagram]
  rw [Category.assoc, ← Category.assoc (nerveMap _),
    nerveMap_comp_eq, ← Category.assoc (nerveMap _), nerveMap_comp_eq]
  congr 1; refine congrArg (· ≫ _) (congrArg nerveMap ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · rcases i with ⟨i⟩; fin_cases i <;> rfl
  · rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
    fin_cases i <;> fin_cases j
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

/-- `sqPosetInclP ≫ sqDiagram` is literally `edgePosetDiagram p_U`. -/
private theorem sqDiagram_restrict_P {X C_U : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    sqPosetInclP.{u + 2} ≫ sqDiagram p_U U' δ_U =
      edgePosetDiagram (A := X) (B := C_U) p_U := by
  dsimp only [sqPosetInclP, sqDiagram, edgePosetDiagram]
  rw [Category.assoc, ← Category.assoc (nerveMap _), nerveMap_comp_eq]
  congr 1; refine congrArg (· ≫ _) (congrArg nerveMap ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · rcases i with ⟨i⟩; fin_cases i <;> rfl
  · rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
    fin_cases i <;> fin_cases j
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

/-- Left-edge order inclusion `(0,0) → (1,0)` into `SqPoset`. -/
private def sqPosetOrderDelta : ULift.{v} (Fin 2) →o SqPoset.{v} where
  toFun i := ULift.up (i.down, 0)
  monotone' _ _ h := Prod.le_def.2 ⟨h, le_rfl⟩

private abbrev sqPosetInclDelta : (Δ[1] : SSet.{v}) ⟶ nerve SqPoset.{v} :=
  (stdSimplex.isoNerve.{v} 1).hom ≫ nerveMap sqPosetOrderDelta.monotone.functor

private theorem sqDiagram_restrict_Delta {X C_U : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    sqPosetInclDelta.{u + 2} ≫ sqDiagram p_U U' δ_U =
      edgePosetDiagram (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge) := by
  dsimp only [sqPosetInclDelta, sqDiagram, edgePosetDiagram]
  rw [Category.assoc, ← Category.assoc (nerveMap _), nerveMap_comp_eq]
  congr 1; refine congrArg (· ≫ _) (congrArg nerveMap ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
  · rcases i with ⟨i⟩; fin_cases i <;> rfl
  · rcases i with ⟨i⟩; rcases j with ⟨j⟩
    have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
    fin_cases i <;> fin_cases j
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
    · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl

/-- Generic helper: for any poset `P` with least element `p₀` and any `F : P ⥤ ForgetEnrichment`,
the restriction of `simplicialOvercategoryFiber (diagram F) (const z)` to `p₀` is a trivial Kan
fibration, hence has a simplicial homotopy inverse! -/
private theorem hasSimplicialHomotopyInverse_fiberRestrict_of_least {P : Type v} [PartialOrder P]
    {B : SmallSimplicialCategory.{v}} [(simplicialNerveFunctor.obj B).Quasicategory]
    (F : P ⥤ ForgetEnrichment SSet.{v} B) (p₀ : P) (hp₀ : ∀ p, p₀ ≤ p) (z : B) :
    let q := nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)
    let j : (Δ[0] : SSet.{v}) ⟶ nerve P := SSet.const (nerveEquiv.symm p₀)
    have hq : j ≫ q = SSet.const (coherentNerveVertex (ForgetEnrichment.to SSet.{v} (F.obj p₀))) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    HasSimplicialHomotopyInverse
      (simplicialOvercategoryFiberRestrict (p := q) j hq
        (SSet.const (coherentNerveVertex z))) := by
  intro q j hq
  have : (SimplicialNerve (ForgetEnrichment SSet.{v} B)).Quasicategory := ‹_›
  let c0 : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex (ForgetEnrichment.to SSet.{v} (F.obj p₀)))
  let cz : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex z)
  have hInit : IsInitial (nerve P) (nerveEquiv.symm p₀) :=
    (isInitial_nerve_iff_nonempty_isInitial p₀).2
      ⟨Limits.IsInitial.ofUniqueHom (fun p ↦ homOfLE (hp₀ p)) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hTrivBase : trivialKanFibrations (simplicialOvercategoryRestrict (p := q) (r := c0) j hq) :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
      j hInit.leftAnodyneExtensions_point hq
  have hPb : IsPullback (simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz)
      (pullback.fst (simplicialOvercategoryProjection q) cz)
      (pullback.fst (simplicialOvercategoryProjection c0) cz)
      (simplicialOvercategoryRestrict (p := q) (r := c0) j hq) := by
    have hComp : simplicialOvercategoryRestrict (p := q) (r := c0) j hq ≫
        simplicialOvercategoryProjection c0 = simplicialOvercategoryProjection q :=
      simplicialOvercategoryRestrict_projection (p := q) (r := c0) j hq
    refine ⟨⟨simplicialOvercategoryFiberRestrict_fst (p := q) (r := c0) j hq cz⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun s ↦ pullback.lift s.snd (s.fst ≫ pullback.snd _ _) (by
        rw [← hComp, ← Category.assoc, ← s.condition, Category.assoc, pullback.condition,
          Category.assoc]))
        (fun s ↦ by
          apply pullback.hom_ext
          · rw [Category.assoc, simplicialOvercategoryFiberRestrict_fst, pullback.lift_fst_assoc]
            exact s.condition.symm
          · rw [Category.assoc, simplicialOvercategoryFiberRestrict_snd, pullback.lift_snd])
        (fun s ↦ pullback.lift_fst _ _ _)
        (fun s m hm1 hm2 ↦ by
          apply pullback.hom_ext
          · rw [pullback.lift_fst, hm2]
          · rw [pullback.lift_snd, ← hm1, Category.assoc, simplicialOvercategoryFiberRestrict_snd])⟩⟩
  have hTrivFib : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz) :=
    trivialKanFibrations.of_isPullback hPb.flip hTrivBase
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTrivFib
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (simplicialOvercategoryFiber q cz).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : (simplicialOvercategoryFiber c0 cz).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalence_of_rlp_monomorphisms hTrivFib)

/-- On any poset `P` with least element `p₀`, `posetConeOp F p₀ hp₀ z` is a simplicial homotopy
equivalence whenever `(z ⟶[SSet] F(p₀))` is a Kan complex and `N(B)` is a quasicategory! -/
private theorem hasSimplicialHomotopyInverse_posetConeOp {P : Type v} [PartialOrder P]
    {B : SmallSimplicialCategory.{v}} [(simplicialNerveFunctor.obj B).Quasicategory]
    (F : P ⥤ ForgetEnrichment SSet.{v} B) (p₀ : P) (hp₀ : ∀ p, p₀ ≤ p) (z : B)
    [(z ⟶[SSet.{v}] ForgetEnrichment.to SSet.{v} (F.obj p₀)).KanComplex] :
    HasSimplicialHomotopyInverse (posetConeOp (B := B) F p₀ hp₀ z) := by
  have : (SimplicialNerve (ForgetEnrichment SSet.{v} B)).Quasicategory := ‹_›
  let y : B := ForgetEnrichment.to SSet.{v} (F.obj p₀)
  let q := nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)
  let j : (Δ[0] : SSet.{v}) ⟶ nerve P := SSet.const (nerveEquiv.symm p₀)
  let c0 : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex y)
  let cz : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex z)
  have hq : j ≫ q = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let g : ULift.{v} (Fin 1) →o P := ⟨fun _ ↦ p₀, fun _ _ _ ↦ le_rfl⟩
  have hRestr : posetConeOp (B := B) F p₀ hp₀ z ≫
      simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz =
      posetConeOp (B := B) (unitPosetFunctor (B := B) y)
        (ULift.up 0) (fun i ↦ Fin.zero_le i.down) z ≫
        (unitPosetFiberIso (B := B) z y).hom := by
    have h1 := posetConeOp_restrict (B := B) F p₀ hp₀ z g (ULift.up 0) (fun i ↦ Fin.zero_le i.down)
    have hWhisk : eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
        (F.map (homOfLE (hp₀ (g (ULift.up 0))))) = 𝟙 _ := by
      have hId : homOfLE (hp₀ (g (ULift.up 0))) = 𝟙 p₀ := Subsingleton.elim _ _
      rw [hId, F.map_id]
      exact eHomWhiskerLeft_id SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.obj p₀)
    rw [hWhisk, Category.id_comp] at h1
    have hF : g.monotone.functor ⋙ F = unitPosetFunctor (B := B) y := by
      refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j u ↦ ?_)
      simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
      have hu : homOfLE (g.monotone (leOfHom u)) = 𝟙 p₀ := Subsingleton.elim _ _
      exact (congrArg F.map hu).trans (F.map_id p₀)
    have hj : (stdSimplex.isoNerve.{v} 0).hom ≫ nerveMap g.monotone.functor = j := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply nerve.ext_of_isThin; funext i; rfl
    have hq_g : (stdSimplex.isoNerve.{v} 0).hom ≫
        (nerveMap (g.monotone.functor ⋙ F) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0 := by
      rw [← nerveMap_comp_eq, Category.assoc, ← Category.assoc (stdSimplex.isoNerve.{v} 0).hom, hj]
      exact hq
    have hComp : simplicialOvercategoryFiberRestrict (p := q)
        (r := nerveMap (g.monotone.functor ⋙ F) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))
        (nerveMap g.monotone.functor)
        (by rw [← Category.assoc, nerveMap_comp_eq]) cz ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq_g cz =
        simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz := by
      apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective; apply Subtype.ext
      rw [simplicialOvercategoryFiberHomEquiv_restrict,
        ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz),
        simplicialOvercategoryFiberHomEquiv_restrict,
        ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) (nerveMap g.monotone.functor) _ _),
        simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
      refine congrArg (· ≫ _) (congrArg simplicialJoinBifunctor.map
        (Prod.ext ((Category.id_comp _).trans (Category.id_comp _).symm) hj))
    rw [← hComp, ← Category.assoc, h1]
    have key : ∀ (G₁ G₂ : ULift.{v} (Fin 1) ⥤ ForgetEnrichment SSet.{v} B) (h : G₁ = G₂)
        (hq1 : (stdSimplex.isoNerve.{v} 0).hom ≫
          (nerveMap G₁ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0)
        (hq2 : (stdSimplex.isoNerve.{v} 0).hom ≫
          (nerveMap G₂ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0),
        eqToHom (by rw [h]) ≫
          posetConeOp (B := B) G₁ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) z ≫
          simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq1 cz =
        posetConeOp (B := B) G₂ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) z ≫
          simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq2 cz := by
      rintro G₁ _ rfl hq1 hq2; exact Category.id_comp _
    have hres := key (g.monotone.functor ⋙ F) (unitPosetFunctor (B := B) y) hF hq_g
      (by rw [← hF]; exact hq_g)
    exact (Category.id_comp _).symm.trans hres
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (simplicialOvercategoryFiber q cz).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : (simplicialOvercategoryFiber c0 cz).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have hRHS : categoricalEquivalences (posetConeOp (B := B) F p₀ hp₀ z ≫
      simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz) := by
    rw [hRestr]
    exact categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_posetConeOp_unit z y) (categoricalEquivalences.of_isIso _)
  have hResCat : categoricalEquivalences
      (simplicialOvercategoryFiberRestrict (p := q) (r := c0) j hq cz) :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
      (hasSimplicialHomotopyInverse_fiberRestrict_of_least F p₀ hp₀ z)
  have : (z ⟶[SSet.{v}] F.obj p₀).KanComplex := ‹_›
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.of_postcomp _ _ hResCat hRHS)

/-- For any iso-invariant full subcomplex `S = fullSubcategory K P` of a quasicategory `K`,
the equivalence core of `S` is literally isomorphic to the component subcomplex of
`equivalenceCore K` on vertices in `S`. -/
private def equivalenceCoreFullSubcategoryIso {K : SSet.{v}} [K.Quasicategory]
    (P : K.HomotopyCategory → Prop)
    (hP : ∀ {x y : K.HomotopyCategory}, (x ≅ y) → (P x ↔ P y)) :
    (equivalenceCore (fullSubcategory K P : SSet.{v}) : SSet.{v}) ≅
      (componentSubcomplex (equivalenceCore K : SSet.{v})
        (fun v ↦ v.1 ∈ (fullSubcategory K P).obj (op ⦋0⦌)) : SSet.{v}) := by
  let S := fullSubcategory K P
  have : (S : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let CS := componentSubcomplex (equivalenceCore K : SSet.{v}) (fun v ↦ v.1 ∈ S.obj (op ⦋0⦌))
  let toFun : (equivalenceCore (S : SSet.{v}) : SSet.{v}) ⟶ (CS : SSet.{v}) :=
    Subcomplex.lift (equivalenceCoreMap S.ι) (by
      rw [range_le_componentSubcomplex_iff]
      intro v
      exact v.1.2)
  have hInv : Subcomplex.range (CS.ι ≫ (equivalenceCore K).ι) ≤ S := by
    rw [show S = fullSubcategory K P from rfl]
    refine range_le_fullSubcategory_of_vertices P _ fun v ↦ ?_
    have hv0 := (mem_componentSubcomplex_iff.1 v.2) 0
    have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
    rw [hid, op_id, (equivalenceCore K : SSet.{v}).map_id] at hv0
    exact (mem_fullSubcategory_obj_zero P v.1.1).1 hv0
  let liftS : (CS : SSet.{v}) ⟶ (S : SSet.{v}) := Subcomplex.lift (CS.ι ≫ (equivalenceCore K).ι) hInv
  have hCS_kan : (CS : SSet.{v}).KanComplex := by
    have : (equivalenceCore K : SSet.{v}).KanComplex := kanComplex_equivalenceCore K
    refine kanComplex_componentSubcomplex fun {x y} e ↦ ?_
    have hIsoCore : IsIso (homMk e) :=
      (homotopyCategory_isGroupoid_of_kanComplex (X := (equivalenceCore K : SSet.{v}))).all_isIso _
    have hIsoK : IsIso (homMk (e.map (equivalenceCore K).ι)) :=
      inferInstanceAs (IsIso ((mapHomotopyCategory (equivalenceCore K).ι).map (homMk e)))
    rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
    exact hP (asIso (homMk (e.map (equivalenceCore K).ι)))
  have hLift : (equivalenceCoreLiftEquiv (CS : SSet.{v}) (S : SSet.{v})).symm liftS ≫
      (equivalenceCore (S : SSet.{v})).ι = liftS :=
    (equivalenceCoreLiftEquiv (CS : SSet.{v}) (S : SSet.{v})).apply_symm_apply liftS
  exact
    { hom := toFun
      inv := (equivalenceCoreLiftEquiv (CS : SSet.{v}) (S : SSet.{v})).symm liftS
      hom_inv_id := by
        apply (cancel_mono (equivalenceCore (S : SSet.{v})).ι).1
        apply (cancel_mono S.ι).1
        rw [Category.assoc, Category.assoc, ← Category.assoc _ (equivalenceCore (S : SSet.{v})).ι,
          hLift, Category.id_comp]
        dsimp only [liftS, toFun]
        rw [Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, equivalenceCoreMap_ι]
      inv_hom_id := by
        apply (cancel_mono CS.ι).1
        apply (cancel_mono (equivalenceCore K).ι).1
        rw [Category.assoc, Category.assoc, Category.id_comp]
        dsimp only [toFun]
        rw [Subcomplex.lift_ι_assoc, equivalenceCoreMap_ι, ← Category.assoc, hLift]
        dsimp only [liftS]
        rw [Subcomplex.lift_ι] }

private theorem equivalenceCoreFullSubcategoryIso_hom_ι {K : SSet.{v}} [K.Quasicategory]
    (P : K.HomotopyCategory → Prop)
    (hP : ∀ {x y : K.HomotopyCategory}, (x ≅ y) → (P x ↔ P y)) :
    (equivalenceCoreFullSubcategoryIso P hP).hom ≫
        (componentSubcomplex (equivalenceCore K : SSet.{v})
          (fun v ↦ v.1 ∈ (fullSubcategory K P).obj (op ⦋0⦌))).ι =
      equivalenceCoreMap (fullSubcategory K P).ι :=
  Subcomplex.lift_ι (equivalenceCoreMap (fullSubcategory K P).ι) (by
    rw [range_le_componentSubcomplex_iff]; intro v; exact v.1.2)

/-- `SSet.uliftFunctor` commutes with `componentSubcomplex`. -/
private def uliftComponentSubcomplexIso {K : SSet.{u + 1}} (P : K _⦋0⦌ → Prop) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj (componentSubcomplex K P : SSet.{u + 1}) ≅
      (componentSubcomplex ((SSet.uliftFunctor.{u + 2, u + 1}).obj K)
        (fun v ↦ P v.down) : SSet.{u + 2}) where
  hom := Subcomplex.lift ((SSet.uliftFunctor.{u + 2, u + 1}).map (componentSubcomplex K P).ι) (by
    rw [range_le_componentSubcomplex_iff]
    intro v
    exact (range_le_componentSubcomplex_iff (componentSubcomplex K P).ι).1
      (fun _ _ ⟨x, hx⟩ ↦ hx ▸ x.2) v.down)
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ ULift.up ⟨x.1.down, by
        rcases d with ⟨m⟩
        rw [mem_componentSubcomplex_iff]
        intro i
        exact (mem_componentSubcomplex_iff.1 x.2) i⟩
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

/-- Transporting `componentSubcomplex` across an isomorphism `e : K ≅ L`. -/
private def componentSubcomplexIsoOfIso {K L : SSet.{v}} (e : K ≅ L)
    {PK : K _⦋0⦌ → Prop} {PL : L _⦋0⦌ → Prop}
    (hEquiv : ∀ x : K _⦋0⦌, PK x ↔ PL (e.hom.app (op ⦋0⦌) x)) :
    (componentSubcomplex K PK : SSet.{v}) ≅ (componentSubcomplex L PL : SSet.{v}) where
  hom := componentSubcomplexMap e.hom (fun x hx ↦ (hEquiv x).1 hx)
  inv := componentSubcomplexMap e.inv (fun y hy ↦ (hEquiv _).2 (by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) y
    change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) y) = y at h
    rw [h]; exact hy))
  hom_inv_id := by
    apply (cancel_mono (componentSubcomplex K PK).ι).1
    rw [Category.assoc, componentSubcomplexMap_ι, componentSubcomplexMap_ι_assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (componentSubcomplex L PL).ι).1
    rw [Category.assoc, componentSubcomplexMap_ι, componentSubcomplexMap_ι_assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem componentSubcomplexIsoOfIso_hom_ι {K L : SSet.{v}} (e : K ≅ L)
    {PK : K _⦋0⦌ → Prop} {PL : L _⦋0⦌ → Prop}
    (hEquiv : ∀ x : K _⦋0⦌, PK x ↔ PL (e.hom.app (op ⦋0⦌) x)) :
    (componentSubcomplexIsoOfIso e hEquiv).hom ≫ (componentSubcomplex L PL).ι =
      (componentSubcomplex K PK).ι ≫ e.hom :=
  componentSubcomplexMap_ι e.hom (fun x hx ↦ (hEquiv x).1 hx)

/-- `catInfinity.homVertexEquiv` agrees with `(functionSpaceVertexEquiv A.1 Z.1).symm` under
`catInfinity.homIsoULiftEquivalenceCore`. -/
private theorem homVertexEquiv_homIsoULiftEquivalenceCore_inv
    (A Z : SmallQuasicategory.{u + 1})
    (v : ((SSet.uliftFunctor.{u + 2, u + 1}).obj
      (equivalenceCore ((ihom A.1).obj Z.1) : SSet.{u + 1})) _⦋0⦌) :
    catInfinity.homVertexEquiv A Z
      ((catInfinity.homIsoULiftEquivalenceCore A Z).inv.app (op ⦋0⦌) v) =
      (functionSpaceVertexEquiv A.1 Z.1).symm v.down.1 := by
  let f := (functionSpaceVertexEquiv A.1 Z.1).symm v.down.1
  have hf_v : functionSpaceVertexEquiv A.1 Z.1 f = v.down.1 :=
    Equiv.apply_symm_apply _ _
  suffices h : (catInfinity.homIsoULiftEquivalenceCore A Z).hom.app (op ⦋0⦌)
      ((catInfinity.homVertexEquiv A Z).symm f) = v by
    have h1 := congrArg (fun t ↦ (catInfinity.homIsoULiftEquivalenceCore A Z).inv.app (op ⦋0⦌) t) h
    have hId := ConcreteCategory.congr_hom
      (NatTrans.congr_app (catInfinity.homIsoULiftEquivalenceCore A Z).hom_inv_id (op ⦋0⦌))
      ((catInfinity.homVertexEquiv A Z).symm f)
    change (catInfinity.homIsoULiftEquivalenceCore A Z).inv.app (op ⦋0⦌)
      ((catInfinity.homIsoULiftEquivalenceCore A Z).hom.app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv A Z).symm f)) = _ at hId
    rw [hId] at h1
    rw [← h1]
    exact Equiv.apply_symm_apply _ _
  have hMono : Mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
      (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1) := by
    have hEq : (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
        simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1 =
        (catInfinity.homIsoULiftEquivalenceCore A Z).inv ≫ catInfinity.homInclusion A Z := by
      rw [Iso.eq_inv_comp]; exact catInfinity.homIsoULiftEquivalenceCore_hom_comp A Z
    rw [hEq]; infer_instance
  apply (SSet.unitHomEquiv _).symm.injective
  apply (cancel_mono ((SSet.uliftFunctor.{u + 2, u + 1}).map
    (equivalenceCore ((ihom A.1).obj Z.1)).ι ≫
    simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1)).1
  have hLeft : (SSet.unitHomEquiv _).symm
      ((catInfinity.homIsoULiftEquivalenceCore A Z).hom.app (op ⦋0⦌)
        ((catInfinity.homVertexEquiv A Z).symm f)) =
      catInfinity.homPointEquiv A Z f ≫ (catInfinity.homIsoULiftEquivalenceCore A Z).hom := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hLeft, Category.assoc, catInfinity.homIsoULiftEquivalenceCore_hom_comp A Z,
    catInfinity.homPointEquiv_homInclusion f]
  let F := SSet.uliftFunctor.{u + 2, u + 1}
  have hcur : Functor.LaxMonoidal.ε F ≫ F.map (curry' f) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1 = curry' (F.map f) := by
    apply uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    change (ρ_ (F.obj A.1)).inv ≫ uncurry (Functor.LaxMonoidal.ε F ≫ F.map (curry' f) ≫
      simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1) = F.map f
    rw [uncurry_natural_left, uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq,
      Functor.LaxMonoidal.right_unitality_inv_assoc, ← Functor.map_comp]
    exact congrArg F.map (MonoidalClosed.uncurry'_curry' f)
  rw [← hcur, ← Category.assoc (Functor.LaxMonoidal.ε F),
    ← Category.assoc ((SSet.unitHomEquiv _).symm v)]
  refine congrArg (· ≫ simplicialULiftExpComparison.{u + 1, u + 2} A.1 Z.1) ?_
  apply (SSet.unitHomEquiv _).injective
  have hv_f : SSet.unitHomEquiv ((ihom A.1).obj Z.1) (curry' f) = v.down.1 := by
    rw [← hf_v]
    apply (functionSpaceVertexEquiv A.1 Z.1).symm.injective
    rw [Equiv.symm_apply_apply]
    have hy : SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom A.1).obj Z.1) (curry' f)) =
        (stdSimplex.isTerminalObj₀.uniqueUpToIso
          CartesianMonoidalCategory.isTerminalTensorUnit).hom ≫ curry' f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    change ((Iso.refl A.1 ⊗ᵢ stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit) ≪≫ ρ_ A.1).inv ≫
        uncurry (SSet.yonedaEquiv.symm (SSet.unitHomEquiv ((ihom A.1).obj Z.1) (curry' f))) ≫ 𝟙 Z.1 = f
    rw [hy, uncurry_natural_left]
    simp only [Iso.refl_inv, tensorIso_inv, Iso.trans_inv, id_tensorHom, Category.assoc]
    rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact MonoidalClosed.uncurry'_curry' f
  have hLHS : SSet.unitHomEquiv (F.obj ((ihom A.1).obj Z.1)) (Functor.LaxMonoidal.ε F ≫ F.map (curry' f)) =
      ULift.up.{u + 2, u + 1} (SSet.unitHomEquiv ((ihom A.1).obj Z.1) (curry' f)) := rfl
  have hRHS : SSet.unitHomEquiv (F.obj ((ihom A.1).obj Z.1))
      ((SSet.unitHomEquiv _).symm v ≫ F.map (equivalenceCore ((ihom A.1).obj Z.1)).ι) =
      ULift.up.{u + 2, u + 1} v.down.1 := by
    have h1 : SSet.unitHomEquiv (F.obj ((ihom A.1).obj Z.1))
        ((SSet.unitHomEquiv _).symm v ≫ F.map (equivalenceCore ((ihom A.1).obj Z.1)).ι) =
        (F.map (equivalenceCore ((ihom A.1).obj Z.1)).ι).app (op ⦋0⦌)
          (SSet.unitHomEquiv _ ((SSet.unitHomEquiv _).symm v)) := rfl
    rw [h1, Equiv.apply_symm_apply]; rfl
  exact hLHS.trans ((congrArg ULift.up.{u + 2, u + 1} hv_f).trans hRHS.symm)

/-- Component subcomplex of a pullback equals the pullback of the component subcomplexes. -/
private def componentSubcomplexPullbackIso {P A B C : SSet.{v}}
    {pA : P ⟶ A} {pB : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (hPb : IsPullback pA pB f g)
    {PP : P _⦋0⦌ → Prop} {PA : A _⦋0⦌ → Prop} {PB : B _⦋0⦌ → Prop}
    (hEquiv : ∀ x : P _⦋0⦌, PP x ↔ PA (pA.app (op ⦋0⦌) x) ∧ PB (pB.app (op ⦋0⦌) x)) :
    (componentSubcomplex P PP : SSet.{v}) ≅
      pullback ((componentSubcomplex A PA).ι ≫ f) ((componentSubcomplex B PB).ι ≫ g) := by
  let f' := (componentSubcomplex A PA).ι ≫ f
  let g' := (componentSubcomplex B PB).ι ≫ g
  let qA := componentSubcomplexMap pA (fun x hx ↦ ((hEquiv x).1 hx).1)
  let qB := componentSubcomplexMap pB (fun x hx ↦ ((hEquiv x).1 hx).2)
  have hCond : qA ≫ f' = qB ≫ g' := by
    dsimp only [f', g']
    rw [← Category.assoc, componentSubcomplexMap_ι, Category.assoc, hPb.w,
      ← Category.assoc, ← componentSubcomplexMap_ι pB, Category.assoc]
  have hLim : IsPullback qA qB f' g' := by
    refine ⟨⟨hCond⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_)⟩⟩
    · let l : s.pt ⟶ P := hPb.lift (s.fst ≫ (componentSubcomplex A PA).ι)
        (s.snd ≫ (componentSubcomplex B PB).ι) (by
          rw [Category.assoc, Category.assoc]; exact s.condition)
      refine Subcomplex.lift l ?_
      rw [range_le_componentSubcomplex_iff]
      intro t
      rw [hEquiv]
      have h1 : pA.app (op ⦋0⦌) (l.app (op ⦋0⦌) t) =
          (componentSubcomplex A PA).ι.app (op ⦋0⦌) (s.fst.app (op ⦋0⦌) t) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (hPb.lift_fst _ _ _) (op ⦋0⦌)) t
      have h2 : pB.app (op ⦋0⦌) (l.app (op ⦋0⦌) t) =
          (componentSubcomplex B PB).ι.app (op ⦋0⦌) (s.snd.app (op ⦋0⦌) t) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (hPb.lift_snd _ _ _) (op ⦋0⦌)) t
      rw [h1, h2]
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by decide
      constructor
      · have hA0 := (mem_componentSubcomplex_iff.1 (s.fst.app (op ⦋0⦌) t).2) 0
        rw [hid, op_id, A.map_id] at hA0; exact hA0
      · have hB0 := (mem_componentSubcomplex_iff.1 (s.snd.app (op ⦋0⦌) t).2) 0
        rw [hid, op_id, B.map_id] at hB0; exact hB0
    · apply (cancel_mono (componentSubcomplex A PA).ι).1
      rw [Category.assoc, componentSubcomplexMap_ι, Subcomplex.lift_ι_assoc, hPb.lift_fst]
    · apply (cancel_mono (componentSubcomplex B PB).ι).1
      rw [Category.assoc, componentSubcomplexMap_ι, Subcomplex.lift_ι_assoc, hPb.lift_snd]
    · apply (cancel_mono (componentSubcomplex P PP).ι).1
      rw [Subcomplex.lift_ι]
      apply hPb.hom_ext
      · rw [Category.assoc, hPb.lift_fst, ← componentSubcomplexMap_ι pA (fun x hx ↦ ((hEquiv x).1 hx).1),
          ← Category.assoc, hm1]
      · rw [Category.assoc, hPb.lift_snd, ← componentSubcomplexMap_ι pB (fun x hx ↦ ((hEquiv x).1 hx).2),
          ← Category.assoc, hm2]
  exact hLim.isoPullback

/-- Iso-invariance of `IsInverseImageFunctor` on `((ihom A.1).obj Z.1).HomotopyCategory`. -/
private theorem isInverseImageFunctor_iff_of_homotopyIso {A Z : SmallQuasicategory.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A.1)
    {x y : ((ihom A.1).obj Z.1).HomotopyCategory} (e : x ≅ y) :
    IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x)) ↔
      IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv y)) := by
  have := Z.2
  have := functorSimplicialSet_quasicategory A.1 Z.1
  have hAre : AreHomotopic
      ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x))
      ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv y)) := by
    rw [areHomotopic_iff_functionSpaceIsoClass_eq]
    have hx : functionSpaceIsoClass ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x)) =
        Quotient.mk (isIsomorphicSetoid _) x := by
      dsimp only [functionSpaceIsoClass]
      rw [Equiv.apply_symm_apply]; rfl
    have hy : functionSpaceIsoClass ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv y)) =
        Quotient.mk (isIsomorphicSetoid _) y := by
      dsimp only [functionSpaceIsoClass]
      rw [Equiv.apply_symm_apply]; rfl
    rw [hx, hy]
    exact Quotient.sound (s := isIsomorphicSetoid _) ⟨e⟩
  exact isInverseImageFunctor_iff_of_areHomotopic hA hAre

private theorem inverseImageFunctors_eq_fullSubcategory (A Z : SmallQuasicategory.{u + 1}) :
    inverseImageFunctors A.1 Z.1 = fullSubcategory ((ihom A.1).obj Z.1)
      (fun x ↦ IsInverseImageFunctor
        ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x))) := by
  obtain ⟨P, hP⟩ := exists_inverseImageFunctors_eq A.1 Z.1
  rw [hP]
  have hPeq : P = fun x ↦ IsInverseImageFunctor
      ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x)) := by
    funext x
    have h1 : HomotopyCategory.objEquiv x ∈ (inverseImageFunctors A.1 Z.1).obj (op ⦋0⦌) ↔
        IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x)) :=
      mem_inverseImageFunctors
    rw [hP, mem_fullSubcategory_obj_zero] at h1
    have hmk : HomotopyCategory.mk (HomotopyCategory.objEquiv x) = x :=
      HomotopyCategory.objEquiv.symm_apply_apply x
    rw [hmk] at h1
    exact propext h1
  rw [hPeq]

/-- Canonical isomorphism identifying `L(core(Fun*(A, Z)))` with the inverse-image component
subcomplex of `(A ⟶[SSet] Z)`. -/
private def uliftCoreInverseImageIso (A Z : SmallQuasicategory.{u + 1})
    (hA : IsInfinityTopos.{u, u + 1} A.1) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (inverseImageFunctors A.1 Z.1 : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (componentSubcomplex (A ⟶[SSet.{u + 2}] Z)
        (fun v ↦ IsInverseImageFunctor (catInfinity.homVertexEquiv A Z v)) : SSet.{u + 2}) := by
  have := Z.2
  have := functorSimplicialSet_quasicategory A.1 Z.1
  let Pinv : ((ihom A.1).obj Z.1).HomotopyCategory → Prop :=
    fun x ↦ IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x))
  have hEqSub : inverseImageFunctors A.1 Z.1 = fullSubcategory ((ihom A.1).obj Z.1) Pinv :=
    inverseImageFunctors_eq_fullSubcategory A Z
  let e0 : (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (inverseImageFunctors A.1 Z.1 : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (fullSubcategory ((ihom A.1).obj Z.1) Pinv : SSet.{u + 1}) : SSet.{u + 1}) :=
    eqToIso (by rw [hEqSub])
  let e1 := (SSet.uliftFunctor.{u + 2, u + 1}).mapIso
    (equivalenceCoreFullSubcategoryIso (K := (ihom A.1).obj Z.1) Pinv
      (fun e ↦ isInverseImageFunctor_iff_of_homotopyIso hA e))
  let e2 := uliftComponentSubcomplexIso
    (K := (equivalenceCore ((ihom A.1).obj Z.1) : SSet.{u + 1}))
    (fun v ↦ v.1 ∈ (fullSubcategory ((ihom A.1).obj Z.1) Pinv).obj (op ⦋0⦌))
  let e3 := componentSubcomplexIsoOfIso (catInfinity.homIsoULiftEquivalenceCore A Z).symm
    (PK := fun v ↦ v.down.1 ∈ (fullSubcategory ((ihom A.1).obj Z.1) Pinv).obj (op ⦋0⦌))
    (PL := fun v ↦ IsInverseImageFunctor (catInfinity.homVertexEquiv A Z v))
    (fun v ↦ by
      rw [← hEqSub, mem_inverseImageFunctors]
      change IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm v.down.1) ↔
        IsInverseImageFunctor (catInfinity.homVertexEquiv A Z
          ((catInfinity.homIsoULiftEquivalenceCore A Z).inv.app (op ⦋0⦌) v))
      rw [homVertexEquiv_homIsoULiftEquivalenceCore_inv A Z v])
  exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3

private theorem uliftCoreInverseImageIso_hom_ι (A Z : SmallQuasicategory.{u + 1})
    (hA : IsInfinityTopos.{u, u + 1} A.1) :
    (uliftCoreInverseImageIso A Z hA).hom ≫ (componentSubcomplex _ _).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (inverseImageFunctors A.1 Z.1).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore A Z).inv := by
  have := Z.2
  have := functorSimplicialSet_quasicategory A.1 Z.1
  let Pinv : ((ihom A.1).obj Z.1).HomotopyCategory → Prop :=
    fun x ↦ IsInverseImageFunctor ((functionSpaceVertexEquiv A.1 Z.1).symm (HomotopyCategory.objEquiv x))
  have hEqSub : inverseImageFunctors A.1 Z.1 = fullSubcategory ((ihom A.1).obj Z.1) Pinv :=
    inverseImageFunctors_eq_fullSubcategory A Z
  dsimp only [uliftCoreInverseImageIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, Category.assoc, componentSubcomplexIsoOfIso_hom_ι,
    ← Category.assoc]
  dsimp only [uliftComponentSubcomplexIso]
  rw [Subcomplex.lift_ι_assoc, Category.assoc (eqToIso _).hom,
    ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp_assoc,
    equivalenceCoreFullSubcategoryIso_hom_ι, ← Category.assoc]
  refine congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore A Z).inv) ?_
  have key : ∀ {S₁ S₂ : ((ihom A.1).obj Z.1).Subcomplex} (h : S₁ = S₂),
      (eqToIso (by rw [h] : (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore (S₁ : SSet.{u + 1}) : SSet.{u + 1}) =
        (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore (S₂ : SSet.{u + 1}) : SSet.{u + 1}))).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap S₂.ι) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap S₁.ι) := by
    rintro S₁ _ rfl; simp
  exact key hEqSub

/-- Canonical isomorphism identifying `L(core(Z_*))` with the final-source component subcomplex of
`(qcArrow ⟶[SSet] Z)`. -/
private def uliftCorePointedObjectsIso (Z : SmallQuasicategory.{u + 1}) :
    (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (pointedObjects Z.1 : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (componentSubcomplex (qcArrow.{u} ⟶[SSet.{u + 2}] Z)
        (fun v ↦ IsFinal Z.1 ((catInfinity.homVertexEquiv qcArrow.{u} Z v).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))) : SSet.{u + 2}) := by
  have := Z.2
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Z.1
  let Ppt : ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1).HomotopyCategory → Prop :=
    fun x ↦ stronglyFinal Z.1 ((mapHomotopyCategory (arrowEndpoint Z.1 0)).obj x)
  have hEqSub : pointedObjects Z.1 = fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt :=
    pointedObjects_eq_fullSubcategory Z.1
  have hPpt : ∀ {x y : ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1).HomotopyCategory},
      (x ≅ y) → (Ppt x ↔ Ppt y) := by
    intro x y e
    dsimp only [Ppt]
    rw [stronglyFinal_iff_isFinal, stronglyFinal_iff_isFinal]
    let e0 := (mapHomotopyCategory (arrowEndpoint Z.1 0)).mapIso e
    exact ⟨fun hx ↦ isFinal_of_nonempty_iso hx ⟨e0⟩,
      fun hy ↦ isFinal_of_nonempty_iso hy ⟨e0.symm⟩⟩
  let e0 : (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (pointedObjects Z.1 : SSet.{u + 1}) : SSet.{u + 1}) ≅
      (SSet.uliftFunctor.{u + 2, u + 1}).obj
        (equivalenceCore (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt : SSet.{u + 1}) :
          SSet.{u + 1}) :=
    eqToIso (by rw [hEqSub])
  let e1 := (SSet.uliftFunctor.{u + 2, u + 1}).mapIso
    (equivalenceCoreFullSubcategoryIso (K := (ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt hPpt)
  let e2 := uliftComponentSubcomplexIso
    (K := (equivalenceCore ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) : SSet.{u + 1}))
    (fun v ↦ v.1 ∈ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt).obj (op ⦋0⦌))
  let e3 := componentSubcomplexIsoOfIso (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z).symm
    (PK := fun v ↦ v.down.1 ∈ (fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt).obj (op ⦋0⦌))
    (PL := fun v ↦ IsFinal Z.1 ((catInfinity.homVertexEquiv qcArrow.{u} Z v).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)))
    (fun v ↦ by
      rw [mem_fullSubcategory_obj_zero]
      dsimp only [Ppt]
      rw [stronglyFinal_iff_isFinal]
      change IsFinal Z.1 (HomotopyCategory.objEquiv
          ((mapHomotopyCategory (arrowEndpoint Z.1 0)).obj (HomotopyCategory.mk v.down.1))) ↔
        IsFinal Z.1 ((catInfinity.homVertexEquiv qcArrow.{u} Z
          ((catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z).inv.app (op ⦋0⦌) v)).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0))
      rw [homVertexEquiv_homIsoULiftEquivalenceCore_inv qcArrow.{u} Z v]
      have hApp : HomotopyCategory.objEquiv
          ((mapHomotopyCategory (arrowEndpoint Z.1 0)).obj (HomotopyCategory.mk v.down.1)) =
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Z.1).symm v.down.1).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) := by
        change (arrowEndpoint Z.1 0).app (op ⦋0⦌) v.down.1 = _
        have hEq : arrowEndpoint Z.1 0 = evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Z.1 := by
          change leftCylinderEndpoint (0 : Fin 2) _ ≫ (ihom.ev Δ[1]).app Z.1 =
            lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Z.1
          refine congrArg (· ≫ (ihom.ev Δ[1]).app Z.1) ?_
          apply CartesianMonoidalCategory.hom_ext
          · simp [leftCylinderEndpoint]
          · simp [leftCylinderEndpoint]
        rw [hEq]
        have hF := evalAtVertex_app_functionSpaceVertexEquiv
          ((functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) Z.1).symm v.down.1)
          (stdSimplex.obj₀Equiv.symm 0)
        rw [Equiv.apply_symm_apply] at hF
        exact hF
      rw [hApp])
  exact e0 ≪≫ e1 ≪≫ e2 ≪≫ e3

private theorem uliftCorePointedObjectsIso_hom_ι (Z : SmallQuasicategory.{u + 1}) :
    (uliftCorePointedObjectsIso Z).hom ≫ (componentSubcomplex _ _).ι =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap (pointedObjects Z.1).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z).inv := by
  have := Z.2
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Z.1
  let Ppt : ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1).HomotopyCategory → Prop :=
    fun x ↦ stronglyFinal Z.1 ((mapHomotopyCategory (arrowEndpoint Z.1 0)).obj x)
  have hEqSub : pointedObjects Z.1 = fullSubcategory ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1) Ppt :=
    pointedObjects_eq_fullSubcategory Z.1
  dsimp only [uliftCorePointedObjectsIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [Category.assoc, Category.assoc, Category.assoc, componentSubcomplexIsoOfIso_hom_ι,
    ← Category.assoc]
  dsimp only [uliftComponentSubcomplexIso]
  rw [Subcomplex.lift_ι_assoc, Category.assoc (eqToIso _).hom,
    ← (SSet.uliftFunctor.{u + 2, u + 1}).map_comp_assoc,
    equivalenceCoreFullSubcategoryIso_hom_ι, ← Category.assoc]
  refine congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z).inv) ?_
  have key : ∀ {A B : ((ihom (Δ[1] : SSet.{u + 1})).obj Z.1).Subcomplex} (h : A = B),
      (eqToIso (by rw [h] : (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore (A : SSet.{u + 1}) : SSet.{u + 1}) =
        (SSet.uliftFunctor.{u + 2, u + 1}).obj (equivalenceCore (B : SSet.{u + 1}) : SSet.{u + 1}))).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap B.ι) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap A.ι) := by
    rintro A _ rfl; simp
  exact key hEqSub

/-- Helper: `SSet.uliftFunctor` preserves pullbacks. -/
private theorem isPullback_uliftFunctor_local {P K L M : SSet.{u + 1}}
    {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M} {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 2, u + 1}).map f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map g)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map a)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 2, u + 1}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

/-- Helper: `posetConeOp` on `edgePosetFunctor f` restricted to `⟨1⟩` equals whiskering by `f`
followed by `posetConeOp` on `unitPosetFunctor (op A)`. -/
private theorem posetConeOp_edgePoset_restrict_target {A B Z : SmallQuasicategory.{u + 1}}
    (f : A.1 ⟶ B.1) :
    posetConeOp (B := ambientOppositeQuasicategories.{u + 1}) (edgePosetFunctor f) ⟨0⟩
        (fun i ↦ Fin.zero_le i.down) (op Z) ≫
      simplicialOvercategoryFiberRestrict
        (p := nerveMap (edgePosetFunctor f) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1}))
        (r := SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op A)))
        (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))))
        (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).injective
          rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))) =
      eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv A B f)) ≫
      posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
        (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op A))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) ≫
      (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z) (op A)).hom := by
  let B_cat := ambientOppositeQuasicategories.{u + 1}
  let F := edgePosetFunctor f
  let q := nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
  let cA : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op A))
  let cz : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op Z))
  let g : ULift.{u + 2} (Fin 1) →o ULift.{u + 2} (Fin 2) := ⟨fun _ ↦ ⟨1⟩, fun _ _ _ ↦ le_rfl⟩
  have h1 := posetConeOp_restrict (B := B_cat) F ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z)
    g ⟨0⟩ (fun i ↦ Fin.zero_le i.down)
  have hF : g.monotone.functor ⋙ F = unitPosetFunctor (B := B_cat) (op A) := by
    refine CategoryTheory.Functor.ext (fun i ↦ rfl) (fun i j u ↦ ?_)
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    have hu : homOfLE (g.monotone (leOfHom u)) = 𝟙 (⟨1⟩ : ULift.{u + 2} (Fin 2)) :=
      Subsingleton.elim _ _
    exact (congrArg F.map hu).trans (F.map_id ⟨1⟩)
  have hj : (stdSimplex.isoNerve.{u + 2} 0).hom ≫ nerveMap g.monotone.functor =
      SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply nerve.ext_of_isThin; funext i; rfl
  have hq : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ q = cA := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hq_g : (stdSimplex.isoNerve.{u + 2} 0).hom ≫
      (nerveMap (g.monotone.functor ⋙ F) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)) = cA := by
    rw [← nerveMap_comp_eq, Category.assoc, ← Category.assoc (stdSimplex.isoNerve.{u + 2} 0).hom, hj]
    exact hq
  have hComp : simplicialOvercategoryFiberRestrict (p := q)
      (r := nerveMap (g.monotone.functor ⋙ F) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat))
      (nerveMap g.monotone.functor)
      (by rw [← Category.assoc, nerveMap_comp_eq]) cz ≫
      simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{u + 2} 0).hom hq_g cz =
      simplicialOvercategoryFiberRestrict (p := q) (r := cA)
        (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hq cz := by
    apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective; apply Subtype.ext
    rw [simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) (r := cA) _ hq cz),
      simplicialOvercategoryFiberHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) (nerveMap g.monotone.functor) _ _),
      simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    refine congrArg (· ≫ _) (congrArg simplicialJoinBifunctor.map
      (Prod.ext ((Category.id_comp _).trans (Category.id_comp _).symm) hj))
  rw [← hComp, ← Category.assoc, h1, Category.assoc]
  refine congrArg (eHomWhiskerLeft SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} (show B_cat from op Z))
    ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv A B f)) ≫ ·) ?_
  have key : ∀ (G₁ G₂ : ULift.{u + 2} (Fin 1) ⥤ ForgetEnrichment SSet.{u + 2} B_cat) (h : G₁ = G₂)
      (hq1 : (stdSimplex.isoNerve.{u + 2} 0).hom ≫
        (nerveMap G₁ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)) = cA)
      (hq2 : (stdSimplex.isoNerve.{u + 2} 0).hom ≫
        (nerveMap G₂ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)) = cA),
      eqToHom (by rw [h]) ≫
        posetConeOp (B := B_cat) G₁ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{u + 2} 0).hom hq1 cz =
      posetConeOp (B := B_cat) G₂ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{u + 2} 0).hom hq2 cz := by
    rintro G₁ _ rfl hq1 hq2; exact Category.id_comp _
  have hres := key (g.monotone.functor ⋙ F) (unitPosetFunctor (B := B_cat) (op A)) hF hq_g
    (by rw [← hF]; exact hq_g)
  exact (Category.id_comp _).symm.trans hres

/-- Congruence for `simplicialOvercategoryFiberRestrict` without unfolding the underlying fiber. -/
private theorem simplicialOvercategoryFiberRestrict_congr {C A B : SSet.{v}}
    {q : B ⟶ C} {r : A ⟶ C} {z : (Δ[0] : SSet.{v}) ⟶ C}
    {i₁ i₂ : A ⟶ B} (h : i₁ = i₂) (hr₁ : i₁ ≫ q = r) (hr₂ : i₂ ≫ q = r) :
    simplicialOvercategoryFiberRestrict (p := q) (r := r) i₁ hr₁ z =
      simplicialOvercategoryFiberRestrict (p := q) (r := r) i₂ hr₂ z := by
  subst h; rfl

private theorem hasSimplicialHomotopyInverse_of_iso {K L : SSet.{v}} (e : K ≅ L) :
    HasSimplicialHomotopyInverse e.hom :=
  ⟨e.inv,
    ⟨simplicialHomotopyOfCylinder (fst K (Δ[1] : SSet.{v}))
      (by rw [e.hom_inv_id]; simp [SSet.ι₀]) (by simp [SSet.ι₁])⟩,
    ⟨simplicialHomotopyOfCylinder (fst L (Δ[1] : SSet.{v}))
      (by rw [e.inv_hom_id]; simp [SSet.ι₀]) (by simp [SSet.ι₁])⟩⟩

private theorem hasSimplicialHomotopyInverse_comp {K L M : SSet.{v}}
    [K.KanComplex] [L.KanComplex] [M.KanComplex]
    {f : K ⟶ L} {g : L ⟶ M}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.comp_mem f g
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hf)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hg))

private theorem homIsoULiftEquivalenceCore_inv_whisker {A B Z : SmallQuasicategory.{u + 1}}
    (f : A.1 ⟶ B.1) :
    (catInfinity.homIsoULiftEquivalenceCore B Z).inv ≫
      eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv A B f)) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (equivalenceCoreMap ((pre f).app Z.1)) ≫
        (catInfinity.homIsoULiftEquivalenceCore A Z).inv :=
  (Iso.eq_comp_inv (catInfinity.homIsoULiftEquivalenceCore A Z)).2
    (by
      rw [Category.assoc, homIsoULiftEquivalenceCore_whisker f, Iso.inv_hom_id_assoc])

/-- Helper: `posetConeOp` on `sqFunctor p_U U' δ_U` restricted along `lPosetInclU ≫ lPosetToSq`
(respectively `lPosetInclD ≫ lPosetToSq`) equals whiskering by `p_U` (respectively `δ_U`) followed
by `posetConeOp` on the corresponding edge poset! -/
private theorem posetConeOp_sqFunctor_restrict_U {X C_U Z : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    posetConeOp (B := ambientOppositeQuasicategories.{u + 1}) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z) ≫
      simplicialOvercategoryFiberRestrict
        (p := sqDiagram p_U U' δ_U)
        (r := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1}))
        (nerveMap (lPosetOrderU.monotone.functor ⋙ lPosetToSq.monotone.functor))
        (by
          rw [← Category.assoc, nerveMap_comp_eq]
          refine congrArg (· ≫ _) (congrArg nerveMap ?_)
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
          · rcases i with ⟨i⟩; fin_cases i <;> rfl
          · rcases i with ⟨i⟩; rcases j with ⟨j⟩
            have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
            fin_cases i <;> fin_cases j
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
            · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))) =
      eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X C_U p_U)) ≫
      posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
        (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U'))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) := by
  let B_cat := ambientOppositeQuasicategories.{u + 1}
  let ιU : ULift.{u + 2} (Fin 2) →o SqPoset.{u + 2} := lPosetToSq.comp lPosetOrderU
  have h1 := posetConeOp_restrict (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z)
    ιU ⟨0⟩ (fun i ↦ Fin.zero_le i.down)
  have hF : ιU.monotone.functor ⋙ sqFunctor p_U U' δ_U =
      edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U') := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  have key : ∀ (G₂ : ULift.{u + 2} (Fin 2) ⥤ ForgetEnrichment SSet.{u + 2} B_cat)
      (h : ιU.monotone.functor ⋙ sqFunctor p_U U' δ_U = G₂)
      (hD2 : nerveMap ιU.monotone.functor ≫ sqDiagram p_U U' δ_U =
        nerveMap G₂ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)),
      posetConeOp (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z) ≫
        simplicialOvercategoryFiberRestrict (p := sqDiagram p_U U' δ_U)
          (nerveMap ιU.monotone.functor) hD2
          (SSet.const (coherentNerveVertex (show B_cat from op Z))) =
        eHomWhiskerLeft SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} (show B_cat from op Z))
          ((sqFunctor p_U U' δ_U).map (homOfLE (sqBot_le (ιU ⟨0⟩)))) ≫
        eqToHom (by rw [← h]; rfl) ≫
        posetConeOp (B := B_cat) G₂ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) := by
    rintro _ rfl hD2; rw [eqToHom_refl, Category.id_comp]; exact h1
  have hRes := key (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) hF
    (by rw [← Category.assoc, nerveMap_comp_eq, hF])
  rw [eqToHom_refl, Category.id_comp] at hRes
  refine (congrArg _ (simplicialOvercategoryFiberRestrict_congr ?_ _ _)).trans hRes
  refine congrArg nerveMap ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)

private theorem posetConeOp_sqFunctor_restrict_D {X C_U Z : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    posetConeOp (B := ambientOppositeQuasicategories.{u + 1}) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z) ≫
      simplicialOvercategoryFiberRestrict
        (p := sqDiagram p_U U' δ_U)
        (r := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) ≫
          ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} ambientOppositeQuasicategories.{u + 1}))
        (nerveMap (lPosetOrderD.monotone.functor ⋙ lPosetToSq.monotone.functor))
        (by
          rw [← Category.assoc, nerveMap_comp_eq]
          refine congrArg (· ≫ _) (congrArg nerveMap ?_)
          refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
          · rcases i with ⟨i⟩; fin_cases i <;> rfl
          · rcases i with ⟨i⟩; rcases j with ⟨j⟩
            have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
            fin_cases i <;> fin_cases j
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
            · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
            · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)
        (SSet.const (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op Z))) =
      eHomWhiskerLeft SSet.{u + 2}
        (ForgetEnrichment.of SSet.{u + 2} (show ambientOppositeQuasicategories.{u + 1} from op Z))
        ((eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv qcArrow.{u} C_U (SSet.yonedaEquiv.symm δ_U.edge))) ≫
      posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
        (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) := by
  let B_cat := ambientOppositeQuasicategories.{u + 1}
  let ιD : ULift.{u + 2} (Fin 2) →o SqPoset.{u + 2} := lPosetToSq.comp lPosetOrderD
  have h1 := posetConeOp_restrict (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z)
    ιD ⟨0⟩ (fun i ↦ Fin.zero_le i.down)
  have hF : ιD.monotone.functor ⋙ sqFunctor p_U U' δ_U =
      edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)) := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  have key : ∀ (G₂ : ULift.{u + 2} (Fin 2) ⥤ ForgetEnrichment SSet.{u + 2} B_cat)
      (h : ιD.monotone.functor ⋙ sqFunctor p_U U' δ_U = G₂)
      (hD2 : nerveMap ιD.monotone.functor ≫ sqDiagram p_U U' δ_U =
        nerveMap G₂ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)),
      posetConeOp (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z) ≫
        simplicialOvercategoryFiberRestrict (p := sqDiagram p_U U' δ_U)
          (nerveMap ιD.monotone.functor) hD2
          (SSet.const (coherentNerveVertex (show B_cat from op Z))) =
        eHomWhiskerLeft SSet.{u + 2} (ForgetEnrichment.of SSet.{u + 2} (show B_cat from op Z))
          ((sqFunctor p_U U' δ_U).map (homOfLE (sqBot_le (ιD ⟨0⟩)))) ≫
        eqToHom (by rw [← h]; rfl) ≫
        posetConeOp (B := B_cat) G₂ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z) := by
    rintro _ rfl hD2; rw [eqToHom_refl, Category.id_comp]; exact h1
  have hRes := key (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) hF
    (by rw [← Category.assoc, nerveMap_comp_eq, hF])
  rw [eqToHom_refl, Category.id_comp] at hRes
  refine (congrArg _ (simplicialOvercategoryFiberRestrict_congr ?_ _ _)).trans hRes
  refine congrArg nerveMap ?_
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ by
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl)


/-- Composition law for `simplicialOvercategoryFiberRestrict`. -/
private theorem simplicialOvercategoryFiberRestrict_comp {C A₁ B₁ A₂ : SSet.{v}}
    {q₁ : B₁ ⟶ C} {r₁ : A₁ ⟶ C} {r₂ : A₂ ⟶ C} {z : (Δ[0] : SSet.{v}) ⟶ C}
    (i₁ : A₁ ⟶ B₁) (hr₁ : i₁ ≫ q₁ = r₁) (i₂ : A₂ ⟶ A₁) (hr₂ : i₂ ≫ r₁ = r₂) :
    simplicialOvercategoryFiberRestrict (p := q₁) (r := r₁) i₁ hr₁ z ≫
      simplicialOvercategoryFiberRestrict (p := r₁) (r := r₂) i₂ hr₂ z =
      simplicialOvercategoryFiberRestrict (p := q₁) (r := r₂) (i₂ ≫ i₁) (by rw [Category.assoc, hr₁, hr₂]) z := by
  apply (simplicialOvercategoryFiberHomEquiv _ _ _).injective; apply Subtype.ext
  rw [simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q₁) (r := r₂) (i₂ ≫ i₁) _ z),
    simplicialOvercategoryFiberHomEquiv_restrict,
    ← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q₁) (r := r₁) i₁ hr₁ z),
    simplicialOvercategoryFiberHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  refine congrArg (· ≫ _) (congrArg simplicialJoinBifunctor.map
    (Prod.ext ((Category.id_comp _).trans (Category.id_comp _).symm) rfl))

/-- Restricting `posetConeOp F p₀ hp₀ z` to the least element `p₀` equals `posetConeOp` on
`unitPosetFunctor (F p₀)`. -/
private theorem posetConeOp_restrict_least {P : Type v} [PartialOrder P]
    {B : SmallSimplicialCategory.{v}}
    (F : P ⥤ ForgetEnrichment SSet.{v} B) (p₀ : P) (hp₀ : ∀ p, p₀ ≤ p) (z : B)
    (hq : SSet.const (nerveEquiv.symm p₀) ≫
      (nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) =
      SSet.const (coherentNerveVertex (ForgetEnrichment.to SSet.{v} (F.obj p₀)))) :
    posetConeOp (B := B) F p₀ hp₀ z ≫
      simplicialOvercategoryFiberRestrict
        (p := nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B))
        (r := SSet.const (coherentNerveVertex (ForgetEnrichment.to SSet.{v} (F.obj p₀))))
        (SSet.const (nerveEquiv.symm p₀)) hq (SSet.const (coherentNerveVertex z)) =
      posetConeOp (B := B) (unitPosetFunctor (B := B) (ForgetEnrichment.to SSet.{v} (F.obj p₀)))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) z ≫
      (unitPosetFiberIso (B := B) z (ForgetEnrichment.to SSet.{v} (F.obj p₀))).hom := by
  let y : B := ForgetEnrichment.to SSet.{v} (F.obj p₀)
  let q := nerveMap F ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)
  let c0 : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex y)
  let cz : (Δ[0] : SSet.{v}) ⟶ SimplicialNerve (ForgetEnrichment SSet.{v} B) :=
    SSet.const (coherentNerveVertex z)
  let g : ULift.{v} (Fin 1) →o P := ⟨fun _ ↦ p₀, fun _ _ _ ↦ le_rfl⟩
  have h1 := posetConeOp_restrict (B := B) F p₀ hp₀ z g ⟨0⟩ (fun i ↦ Fin.zero_le i.down)
  have hWh : eHomWhiskerLeft SSet.{v} (ForgetEnrichment.of SSet.{v} z)
      (F.map (homOfLE (hp₀ (g ⟨0⟩)))) = 𝟙 _ := by
    have hid : homOfLE (hp₀ (g ⟨0⟩)) = 𝟙 p₀ := Subsingleton.elim _ _
    rw [hid, F.map_id]
    exact eHomWhiskerLeft_id SSet.{v} (ForgetEnrichment.of SSet.{v} z) (F.obj p₀)
  rw [hWh, Category.id_comp] at h1
  have hF : g.monotone.functor ⋙ F = unitPosetFunctor (B := B) y := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j u ↦ ?_)
    simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]
    have hu : homOfLE (g.monotone (leOfHom u)) = 𝟙 p₀ := Subsingleton.elim _ _
    exact (congrArg F.map hu).trans (F.map_id p₀)
  have hj : (stdSimplex.isoNerve.{v} 0).hom ≫ nerveMap g.monotone.functor =
      SSet.const (nerveEquiv.symm p₀) := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply nerve.ext_of_isThin; funext i; rfl
  have hq_g : (stdSimplex.isoNerve.{v} 0).hom ≫
      (nerveMap (g.monotone.functor ⋙ F) ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0 := by
    rw [← nerveMap_comp_eq, Category.assoc, ← Category.assoc (stdSimplex.isoNerve.{v} 0).hom, hj]
    exact hq
  have hComp : simplicialOvercategoryFiberRestrict (p := q) (nerveMap g.monotone.functor)
      (by rw [← Category.assoc, nerveMap_comp_eq]) cz ≫
      simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq_g cz =
      simplicialOvercategoryFiberRestrict (p := q) (r := c0) (SSet.const (nerveEquiv.symm p₀)) hq cz :=
    (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
      (simplicialOvercategoryFiberRestrict_congr hj _ _)
  rw [← hComp, ← Category.assoc, h1]
  have key : ∀ (G₁ G₂ : ULift.{v} (Fin 1) ⥤ ForgetEnrichment SSet.{v} B) (h : G₁ = G₂)
      (hq1 : (stdSimplex.isoNerve.{v} 0).hom ≫
        (nerveMap G₁ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0)
      (hq2 : (stdSimplex.isoNerve.{v} 0).hom ≫
        (nerveMap G₂ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{v} B)) = c0),
      eqToHom (by rw [h]) ≫
        posetConeOp (B := B) G₁ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) z ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq1 cz =
      posetConeOp (B := B) G₂ ⟨0⟩ (fun i ↦ Fin.zero_le i.down) z ≫
        simplicialOvercategoryFiberRestrict (stdSimplex.isoNerve.{v} 0).hom hq2 cz := by
    rintro G₁ _ rfl hq1 hq2; exact Category.id_comp _
  exact (Category.id_comp _).symm.trans (key _ _ hF hq_g (by rw [← hF]; exact hq_g))

/-- `simplicialOvercategoryFiberRestrict` along the identity morphism is the identity. -/
private theorem simplicialOvercategoryFiberRestrict_id_local {C K : SSet.{v}}
    (q : K ⟶ C) (z : (Δ[0] : SSet.{v}) ⟶ C) :
    simplicialOvercategoryFiberRestrict (p := q) (r := q) (𝟙 K) (Category.id_comp q) z = 𝟙 _ := by
  apply (simplicialOvercategoryFiberHomEquiv q z _).injective; apply Subtype.ext
  rw [← Category.id_comp (simplicialOvercategoryFiberRestrict (p := q) (r := q) (𝟙 K) (Category.id_comp q) z),
    simplicialOvercategoryFiberHomEquiv_restrict]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The strict pullback decomposition of `simplicialOvercategoryFiber Q_L z` as the pullback of
the two edge-poset fibers `F_D` and `F_U` over `F_0`. -/
private theorem fiberPsi_LPoset_isPullback
    {X C_U Z_qc : SmallQuasicategory.{u + 1}}
    (p_U : X.1 ⟶ C_U.1) (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌}
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U')) :
    let B_cat := ambientOppositeQuasicategories.{u + 1}
    let z : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op Z_qc))
    let Q := sqDiagram p_U U' δ_U
    let Q_L := nerveMap lPosetToSq.{u + 2}.monotone.functor ≫ Q
    let qU := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
    let qD := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
    let c0 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op qcPoint.{u}))
    have hLU : nerveMap lPosetOrderU.{u + 2}.monotone.functor ≫ Q_L = qU := by
      dsimp only [Q_L, Q, qU, sqDiagram]
      rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
      refine congrArg (· ≫ _) (congrArg nerveMap ?_)
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
      · rcases i with ⟨i⟩; fin_cases i <;> rfl
      · rcases i with ⟨i⟩; rcases j with ⟨j⟩
        have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
        fin_cases i <;> fin_cases j
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    have hLD : nerveMap lPosetOrderD.{u + 2}.monotone.functor ≫ Q_L = qD := by
      dsimp only [Q_L, Q, qD, sqDiagram]
      rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
      refine congrArg (· ≫ _) (congrArg nerveMap ?_)
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
      · rcases i with ⟨i⟩; fin_cases i <;> rfl
      · rcases i with ⟨i⟩; rcases j with ⟨j⟩
        have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
        fin_cases i <;> fin_cases j
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
        · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
        · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
    have hU0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qU = c0 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    have hD0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qD = c0 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    IsPullback
      (simplicialOvercategoryFiberRestrict (p := Q_L) (r := qD) (nerveMap lPosetOrderD.monotone.functor) hLD z)
      (simplicialOvercategoryFiberRestrict (p := Q_L) (r := qU) (nerveMap lPosetOrderU.monotone.functor) hLU z)
      (simplicialOvercategoryFiberRestrict (p := qD) (r := c0) (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hD0 z)
      (simplicialOvercategoryFiberRestrict (p := qU) (r := c0) (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hU0 z) := by
  dsimp only
  let B_cat := ambientOppositeQuasicategories.{u + 1}
  let z : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op Z_qc))
  let Q := sqDiagram p_U U' δ_U
  let Q_L := nerveMap lPosetToSq.{u + 2}.monotone.functor ≫ Q
  let qU := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
  let qD := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
  let c0 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op qcPoint.{u}))
  have hLU : nerveMap lPosetOrderU.{u + 2}.monotone.functor ≫ Q_L = qU := by
    dsimp only [Q_L, Q, qU, sqDiagram]
    rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
    refine congrArg (· ≫ _) (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  have hLD : nerveMap lPosetOrderD.{u + 2}.monotone.functor ≫ Q_L = qD := by
    dsimp only [Q_L, Q, qD, sqDiagram]
    rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
    refine congrArg (· ≫ _) (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  have hU0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qU = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hD0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qD = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let eL := overcategoryFiberLPosetIso Q_L z
  let eU : simplicialOvercategoryFiber (lPosetInclU ≫ Q_L) z ≅ simplicialOvercategoryFiber qU z :=
    { hom := simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ Q_L) (r := qU)
        (stdSimplex.isoNerve.{u + 2} 1).inv (by
          dsimp only [lPosetInclU]; rw [← Category.assoc, Iso.inv_hom_id_assoc]; exact hLU) z
      inv := simplicialOvercategoryFiberRestrict (p := qU) (r := lPosetInclU ≫ Q_L)
        (stdSimplex.isoNerve.{u + 2} 1).hom (by
          dsimp only [lPosetInclU]; rw [Category.assoc, hLU]) z
      hom_inv_id := by
        refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans ?_
        have h : (stdSimplex.isoNerve.{u + 2} 1).hom ≫ (stdSimplex.isoNerve.{u + 2} 1).inv = 𝟙 _ :=
          Iso.hom_inv_id _
        simpa only [h] using simplicialOvercategoryFiberRestrict_id_local (lPosetInclU ≫ Q_L) z
      inv_hom_id := by
        refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans ?_
        have h : (stdSimplex.isoNerve.{u + 2} 1).inv ≫ (stdSimplex.isoNerve.{u + 2} 1).hom = 𝟙 _ :=
          Iso.inv_hom_id _
        simpa only [h] using simplicialOvercategoryFiberRestrict_id_local qU z }
  let eD : simplicialOvercategoryFiber (lPosetInclD ≫ Q_L) z ≅ simplicialOvercategoryFiber qD z :=
    { hom := simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ Q_L) (r := qD)
        (stdSimplex.isoNerve.{u + 2} 1).inv (by
          dsimp only [lPosetInclD]; rw [← Category.assoc, Iso.inv_hom_id_assoc]; exact hLD) z
      inv := simplicialOvercategoryFiberRestrict (p := qD) (r := lPosetInclD ≫ Q_L)
        (stdSimplex.isoNerve.{u + 2} 1).hom (by
          dsimp only [lPosetInclD]; rw [Category.assoc, hLD]) z
      hom_inv_id := by
        refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans ?_
        have h : (stdSimplex.isoNerve.{u + 2} 1).hom ≫ (stdSimplex.isoNerve.{u + 2} 1).inv = 𝟙 _ :=
          Iso.hom_inv_id _
        simpa only [h] using simplicialOvercategoryFiberRestrict_id_local (lPosetInclD ≫ Q_L) z
      inv_hom_id := by
        refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans ?_
        have h : (stdSimplex.isoNerve.{u + 2} 1).inv ≫ (stdSimplex.isoNerve.{u + 2} 1).hom = 𝟙 _ :=
          Iso.inv_hom_id _
        simpa only [h] using simplicialOvercategoryFiberRestrict_id_local qD z }
  have h0eq : (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let e0 : simplicialOvercategoryFiber ((stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L) z ≅
      simplicialOvercategoryFiber c0 z :=
    eqToIso (by rw [h0eq])
  have hPbOrig : IsPullback
      (simplicialOvercategoryFiberRestrict (p := Q_L) (r := lPosetInclU ≫ Q_L) lPosetInclU rfl z)
      (simplicialOvercategoryFiberRestrict (p := Q_L) (r := lPosetInclD ≫ Q_L) lPosetInclD rfl z)
      (simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ Q_L)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L) (stdSimplex.δ (0 : Fin 2))
        (Category.assoc _ _ _).symm z)
      (simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ Q_L)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L) (stdSimplex.δ (0 : Fin 2))
        (by rw [← Category.assoc, isPushout_nerveLPoset.w]) z) := by
    have hBase := IsPullback.of_hasPullback
      (simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ Q_L)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L) (stdSimplex.δ (0 : Fin 2))
        (Category.assoc _ _ _).symm z)
      (simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ Q_L)
        (r := (stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU) ≫ Q_L) (stdSimplex.δ (0 : Fin 2))
        (by rw [← Category.assoc, isPushout_nerveLPoset.w]) z)
    refine hBase.of_iso eL.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (Category.comp_id _) (Category.comp_id _)
    · dsimp only [Iso.refl_hom, Iso.symm_hom]; rw [Category.comp_id]
      refine (Iso.eq_inv_comp eL).2 ?_
      dsimp only [eL, overcategoryFiberLPosetIso]
      exact IsPullback.isoPullback_hom_fst _
    · dsimp only [Iso.refl_hom, Iso.symm_hom]; rw [Category.comp_id]
      refine (Iso.eq_inv_comp eL).2 ?_
      dsimp only [eL, overcategoryFiberLPosetIso]
      exact IsPullback.isoPullback_hom_snd _
  exact hPbOrig.flip.of_iso (Iso.refl _) eD eU e0
    (by
      dsimp only [Iso.refl_hom]; rw [Category.id_comp]
      refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr ?_ _ _)
      dsimp only [lPosetInclD]; rw [Iso.inv_hom_id_assoc])
    (by
      dsimp only [Iso.refl_hom]; rw [Category.id_comp]
      refine (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr ?_ _ _)
      dsimp only [lPosetInclU]; rw [Iso.inv_hom_id_assoc])
    (by
      have key : ∀ {r' : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}} (hr : r' = c0)
          (h1 : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclD ≫ Q_L = r'),
          simplicialOvercategoryFiberRestrict (p := lPosetInclD ≫ Q_L) (r := r')
            (stdSimplex.δ (0 : Fin 2)) h1 z ≫ (eqToIso (by rw [hr])).hom =
          eD.hom ≫ simplicialOvercategoryFiberRestrict (p := qD) (r := c0)
            (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hD0 z := by
        rintro _ rfl h1
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        refine Eq.symm ((simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
          (simplicialOvercategoryFiberRestrict_congr ?_ _ _))
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      exact key h0eq _)
    (by
      have key : ∀ {r' : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}} (hr : r' = c0)
          (h1 : stdSimplex.δ (0 : Fin 2) ≫ lPosetInclU ≫ Q_L = r'),
          simplicialOvercategoryFiberRestrict (p := lPosetInclU ≫ Q_L) (r := r')
            (stdSimplex.δ (0 : Fin 2)) h1 z ≫ (eqToIso (by rw [hr])).hom =
          eU.hom ≫ simplicialOvercategoryFiberRestrict (p := qU) (r := c0)
            (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hU0 z := by
        rintro _ rfl h1
        simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
        refine Eq.symm ((simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
          (simplicialOvercategoryFiberRestrict_congr ?_ _ _))
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.ext; intro i; fin_cases i; rfl
      exact key h0eq _)

set_option maxHeartbeats 800000 in
/-- **Main fiberwise evaluation theorem for Part A**:
for any ∞-topos `Z` and any classifying square `(p_U, U', δ_U)` for which `lTopSectionEvaluation`
is a categorical equivalence, the restriction map `Ψ_Z : componentSubcomplex F_Q P_Q ⟶ componentSubcomplex F_L P_L`
is a simplicial homotopy equivalence over `componentSubcomplex F_X P_X`, and hence induces a
simplicial homotopy equivalence on every strict vertex fiber over `φ : componentSubcomplex F_X P_X`. -/
private theorem fiberPsi_strictFiber_homotopyInverse
    {X C_U : SmallQuasicategory.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X.1) (hC_U : IsInfinityTopos.{u, u + 1} C_U.1)
    {p_U : X.1 ⟶ C_U.1} (hp_U : IsInverseImageFunctor p_U)
    (U' : X.1 _⦋0⦌) {o_U : C_U.1 _⦋0⦌} (ho_U : IsFinal C_U.1 o_U)
    (δ_U : Edge o_U (p_U.app (op ⦋0⦌) U'))
    (Z : LTopStrict.{u})
    (hClass : categoricalEquivalences
      (lTopSectionEvaluation (X := LTopStrict.of hX) (A := LTopStrict.of hC_U) hp_U δ_U ho_U Z)) :
    let B_cat := ambientOppositeQuasicategories.{u + 1}
    let Z_qc : SmallQuasicategory.{u + 1} := Z.val
    let z : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op Z_qc))
    let Q := sqDiagram p_U U' δ_U
    let Q_L := nerveMap lPosetToSq.{u + 2}.monotone.functor ≫ Q
    let F_Q := simplicialOvercategoryFiber Q z
    let F_L := simplicialOvercategoryFiber Q_L z
    let cC : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op C_U))
    let cX : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op X))
    let c1 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      SSet.const (coherentNerveVertex (show B_cat from op qcArrow.{u}))
    have hQC : SSet.const (nerveEquiv.symm sqBot.{u + 2}) ≫ Q = cC := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    have hLX : SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) ≫ Q_L = cX := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    have hL1 : SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) ≫ Q_L = c1 := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    have hQX : SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) ≫ Q = cX := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      apply (coherentNerveVertexEquiv B_cat).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
    let res_QL : F_Q ⟶ F_L := simplicialOvercategoryFiberRestrict (nerveMap lPosetToSq.monotone.functor) rfl z
    let res_QC : F_Q ⟶ simplicialOvercategoryFiber cC z :=
      simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm sqBot)) hQC z
    let res_QX : F_Q ⟶ simplicialOvercategoryFiber cX z :=
      simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm sqTopRight)) hQX z
    let res_LX : F_L ⟶ simplicialOvercategoryFiber cX z :=
      simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (lPosetOrderU ⟨0⟩))) hLX z
    let res_L1 : F_L ⟶ simplicialOvercategoryFiber c1 z :=
      simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (lPosetOrderD ⟨0⟩))) hL1 z
    let P_Q : F_Q _⦋0⦌ → Prop := fun w ↦ IsInverseImageFunctor (fiberVertexFunctor C_U Z_qc (res_QC.app (op ⦋0⦌) w))
    let P_L : F_L _⦋0⦌ → Prop := fun w ↦
      IsInverseImageFunctor (fiberVertexFunctor X Z_qc (res_LX.app (op ⦋0⦌) w)) ∧
      IsFinal Z_qc.1 ((fiberVertexFunctor qcArrow.{u} Z_qc (res_L1.app (op ⦋0⦌) w)).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))
    let P_X : (simplicialOvercategoryFiber cX z) _⦋0⦌ → Prop :=
      fun w ↦ IsInverseImageFunctor (fiberVertexFunctor X Z_qc w)
    ∃ (hMapQL : ∀ w, P_Q w → P_L (res_QL.app (op ⦋0⦌) w))
      (hMapQX : ∀ w, P_Q w → P_X (res_QX.app (op ⦋0⦌) w))
      (hMapLX : ∀ w, P_L w → P_X (res_LX.app (op ⦋0⦌) w)),
      let Ψ := componentSubcomplexMap res_QL hMapQL
      let πQ := componentSubcomplexMap res_QX hMapQX
      let πL := componentSubcomplexMap res_LX hMapLX
      HasSimplicialHomotopyInverse Ψ ∧
      (∀ (hComm : Ψ ≫ πL = πQ) (φ : (componentSubcomplex (simplicialOvercategoryFiber cX z) P_X : SSet.{u + 2}) _⦋0⦌),
        HasSimplicialHomotopyInverse (vertexFiberMap πQ πL Ψ hComm (SSet.const φ))) := by
  dsimp only
  let B_cat := ambientOppositeQuasicategories.{u + 1}
  let Z_qc : SmallQuasicategory.{u + 1} := Z.val
  have hZ := Z.property
  have := hX.quasicategory_ambient
  have := hC_U.quasicategory_ambient
  have := hZ.quasicategory_ambient
  have : ambientOppositeCatInfinity.{u + 1}.Quasicategory := inferInstance
  have : (SimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)).Quasicategory :=
    inferInstanceAs (ambientOppositeCatInfinity.{u + 1}.Quasicategory)
  let z : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op Z_qc))
  let Q := sqDiagram p_U U' δ_U
  let Q_L := nerveMap lPosetToSq.{u + 2}.monotone.functor ≫ Q
  let F_Q := simplicialOvercategoryFiber Q z
  let F_L := simplicialOvercategoryFiber Q_L z
  let cC : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op C_U))
  let cX : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op X))
  let c1 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op qcArrow.{u}))
  let c0 : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    SSet.const (coherentNerveVertex (show B_cat from op qcPoint.{u}))
  have hQC : SSet.const (nerveEquiv.symm sqBot.{u + 2}) ≫ Q = cC := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hLX : SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) ≫ Q_L = cX := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hL1 : SSet.const (nerveEquiv.symm (lPosetOrderD.{u + 2} ⟨0⟩)) ≫ Q_L = c1 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hQX : SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) ≫ Q = cX := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let res_QL : F_Q ⟶ F_L := simplicialOvercategoryFiberRestrict (nerveMap lPosetToSq.monotone.functor) rfl z
  let res_QC : F_Q ⟶ simplicialOvercategoryFiber cC z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm sqBot)) hQC z
  let res_QX : F_Q ⟶ simplicialOvercategoryFiber cX z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm sqTopRight)) hQX z
  let res_LX : F_L ⟶ simplicialOvercategoryFiber cX z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (lPosetOrderU ⟨0⟩))) hLX z
  let res_L1 : F_L ⟶ simplicialOvercategoryFiber c1 z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (lPosetOrderD ⟨0⟩))) hL1 z
  let P_Q : F_Q _⦋0⦌ → Prop := fun w ↦ IsInverseImageFunctor (fiberVertexFunctor C_U Z_qc (res_QC.app (op ⦋0⦌) w))
  let P_L : F_L _⦋0⦌ → Prop := fun w ↦
    IsInverseImageFunctor (fiberVertexFunctor X Z_qc (res_LX.app (op ⦋0⦌) w)) ∧
    IsFinal Z_qc.1 ((fiberVertexFunctor qcArrow.{u} Z_qc (res_L1.app (op ⦋0⦌) w)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
  let P_X : (simplicialOvercategoryFiber cX z) _⦋0⦌ → Prop :=
    fun w ↦ IsInverseImageFunctor (fiberVertexFunctor X Z_qc w)
  have hQL_LX : res_QL ≫ res_LX = res_QX :=
    (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
      (simplicialOvercategoryFiberRestrict_congr (by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
        apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
  have hMapQX : ∀ w, P_Q w → P_X (res_QX.app (op ⦋0⦌) w) := by
    intro w hw
    let resP := simplicialOvercategoryFiberRestrict (p := Q) (r := edgePosetDiagram p_U)
      sqPosetInclP (sqDiagram_restrict_P p_U U' δ_U) z
    have hP0 : resP ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one p_U) z = res_QC :=
      (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
    have hP1 : resP ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero p_U) z = res_QX :=
      (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
    have hAre := areHomotopic_fiberVertexFunctor_of_edgeRestrict (Z := Z_qc) p_U (resP.app (op ⦋0⦌) w)
    have hw0 : (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
        (edgePosetDiagram_δ_one p_U) z).app (op ⦋0⦌) (resP.app (op ⦋0⦌) w) = res_QC.app (op ⦋0⦌) w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hP0 (op ⦋0⦌)) w
    have hw1 : (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
        (edgePosetDiagram_δ_zero p_U) z).app (op ⦋0⦌) (resP.app (op ⦋0⦌) w) = res_QX.app (op ⦋0⦌) w :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hP1 (op ⦋0⦌)) w
    rw [hw0, hw1] at hAre
    exact (isInverseImageFunctor_iff_of_areHomotopic hX hAre).2 (hp_U.comp hw)
  have hMapQL : ∀ w, P_Q w → P_L (res_QL.app (op ⦋0⦌) w) := by
    intro w hw
    constructor
    · have hEq : res_LX.app (op ⦋0⦌) (res_QL.app (op ⦋0⦌) w) = res_QX.app (op ⦋0⦌) w :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hQL_LX (op ⦋0⦌)) w
      rw [hEq]; exact hMapQX w hw
    · let resD := simplicialOvercategoryFiberRestrict (p := Q)
        (r := edgePosetDiagram (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge))
        sqPosetInclDelta (sqDiagram_restrict_Delta p_U U' δ_U) z
      have hD0 : resD ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
          (edgePosetDiagram_δ_one (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) z = res_QC :=
        (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
          (simplicialOvercategoryFiberRestrict_congr (by
            apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
            apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
      have hD1 : resD ≫ simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
          (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) z = res_QL ≫ res_L1 := by
        rw [simplicialOvercategoryFiberRestrict_comp, simplicialOvercategoryFiberRestrict_comp]
        exact simplicialOvercategoryFiberRestrict_congr (by
          apply SSet.yonedaEquiv.injective
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _
      have hAre := areHomotopic_fiberVertexFunctor_of_edgeRestrict (Z := Z_qc)
        (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge) (resD.app (op ⦋0⦌) w)
      have hw0 : (simplicialOvercategoryFiberRestrict (stdSimplex.δ (1 : Fin 2))
          (edgePosetDiagram_δ_one (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) z).app
            (op ⦋0⦌) (resD.app (op ⦋0⦌) w) = res_QC.app (op ⦋0⦌) w :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hD0 (op ⦋0⦌)) w
      have hw1 : (simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2))
          (edgePosetDiagram_δ_zero (A := qcArrow.{u}) (B := C_U) (SSet.yonedaEquiv.symm δ_U.edge)) z).app
            (op ⦋0⦌) (resD.app (op ⦋0⦌) w) = res_L1.app (op ⦋0⦌) (res_QL.app (op ⦋0⦌) w) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hD1 (op ⦋0⦌)) w
      rw [hw0, hw1] at hAre
      rw [isFinal_app_iff_of_areHomotopic hAre (stdSimplex.obj₀Equiv.symm 0)]
      have hSrc : (SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = o_U := by
        have h := edge_δ_one (SSet.yonedaEquiv.symm δ_U.edge)
        rw [Equiv.apply_symm_apply, δ_U.src_eq] at h
        exact h.symm
      change IsFinal Z_qc.1 ((fiberVertexFunctor C_U Z_qc (res_QC.app (op ⦋0⦌) w)).app (op ⦋0⦌)
        ((SSet.yonedaEquiv.symm δ_U.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      rw [hSrc]
      exact hw.isFinal ho_U
  have hMapLX : ∀ w, P_L w → P_X (res_LX.app (op ⦋0⦌) w) := fun _ hw ↦ hw.1
  refine ⟨hMapQL, hMapQX, hMapLX, ?_⟩
  have hPX_inv : ∀ {x y : (simplicialOvercategoryFiber cX z) _⦋0⦌}, Edge x y → (P_X x ↔ P_X y) :=
    fun e ↦ isInverseImageFunctor_iff_of_areHomotopic hX (areHomotopic_fiberVertexFunctor_of_edge e)
  have hPQ_inv : ∀ {x y : F_Q _⦋0⦌}, Edge x y → (P_Q x ↔ P_Q y) :=
    fun e ↦ isInverseImageFunctor_iff_of_areHomotopic hC_U
      (areHomotopic_fiberVertexFunctor_of_edge (e.map res_QC))
  have hPL_inv : ∀ {x y : F_L _⦋0⦌}, Edge x y → (P_L x ↔ P_L y) := fun e ↦
    and_congr (hPX_inv (e.map res_LX))
      (isFinal_app_iff_of_areHomotopic (areHomotopic_fiberVertexFunctor_of_edge (e.map res_L1)) _)
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : F_Q.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : F_L.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : (simplicialOvercategoryFiber cX z).KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : (simplicialOvercategoryFiber c0 z).KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : (componentSubcomplex F_Q P_Q : SSet.{u + 2}).KanComplex := kanComplex_componentSubcomplex hPQ_inv
  have : (componentSubcomplex F_L P_L : SSet.{u + 2}).KanComplex := kanComplex_componentSubcomplex hPL_inv
  have : (componentSubcomplex (simplicialOvercategoryFiber cX z) P_X : SSet.{u + 2}).KanComplex :=
    kanComplex_componentSubcomplex hPX_inv
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let qU := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
  let qD := nerveMap (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) ≫
    ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 2} B_cat)
  let F_U := simplicialOvercategoryFiber qU z
  let F_D := simplicialOvercategoryFiber qD z
  have : F_U.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have : F_D.KanComplex := kanComplex_pullback_of_rightFibrations _
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  have hUX : SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2))) ≫ qU = cX := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hU0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qU = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hD1 : SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2))) ≫ qD = c1 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  have hD0 : SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) ≫ qD = c0 := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    apply (coherentNerveVertexEquiv B_cat).injective
    rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl
  let res_UX : F_U ⟶ simplicialOvercategoryFiber cX z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2)))) hUX z
  let res_U0 : F_U ⟶ simplicialOvercategoryFiber c0 z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hU0 z
  let res_D1 : F_D ⟶ simplicialOvercategoryFiber c1 z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 2)))) hD1 z
  let res_D0 : F_D ⟶ simplicialOvercategoryFiber c0 z :=
    simplicialOvercategoryFiberRestrict (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2)))) hD0 z
  let P_U : F_U _⦋0⦌ → Prop := fun w ↦ P_X (res_UX.app (op ⦋0⦌) w)
  let P_D : F_D _⦋0⦌ → Prop := fun w ↦
    IsFinal Z_qc.1 ((fiberVertexFunctor qcArrow.{u} Z_qc (res_D1.app (op ⦋0⦌) w)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
  have hPU_inv : ∀ {x y : F_U _⦋0⦌}, Edge x y → (P_U x ↔ P_U y) := fun e ↦ hPX_inv (e.map res_UX)
  have hPD_inv : ∀ {x y : F_D _⦋0⦌}, Edge x y → (P_D x ↔ P_D y) := fun e ↦
    isFinal_app_iff_of_areHomotopic (areHomotopic_fiberVertexFunctor_of_edge (e.map res_D1)) _
  have : (componentSubcomplex F_U P_U : SSet.{u + 2}).KanComplex := kanComplex_componentSubcomplex hPU_inv
  have : (componentSubcomplex F_D P_D : SSet.{u + 2}).KanComplex := kanComplex_componentSubcomplex hPD_inv
  let coneQ := posetConeOp (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z_qc)
  let coneU := posetConeOp (B := B_cat) (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U'))
    ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc)
  let coneD := posetConeOp (B := B_cat) (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)))
    ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc)
  let cone0 := posetConeOp (B := B_cat) (unitPosetFunctor (B := B_cat) (op qcPoint.{u}))
    ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc) ≫ (unitPosetFiberIso (B := B_cat) (op Z_qc) (op qcPoint.{u})).hom
  have hConeQ_vert : ∀ v : (C_U ⟶[SSet.{u + 2}] Z_qc) _⦋0⦌,
      IsInverseImageFunctor (catInfinity.homVertexEquiv C_U Z_qc v) ↔ P_Q (coneQ.app (op ⦋0⦌) v) := by
    intro v
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
      (posetConeOp_restrict_least (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z_qc) hQC) (op ⦋0⦌)) v
    change res_QC.app (op ⦋0⦌) (coneQ.app (op ⦋0⦌) v) =
      ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op C_U))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z_qc) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z_qc) (op C_U)).hom).app
          (op ⦋0⦌)) v at hv
    dsimp only [P_Q]; rw [hv, fiberVertexFunctor_posetConeOp_unit C_U Z_qc v]
  have hConeU_vert : ∀ v : (X ⟶[SSet.{u + 2}] Z_qc) _⦋0⦌,
      IsInverseImageFunctor (catInfinity.homVertexEquiv X Z_qc v) ↔ P_U (coneU.app (op ⦋0⦌) v) := by
    intro v
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
      (posetConeOp_restrict_least (B := B_cat) (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U'))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc) hUX) (op ⦋0⦌)) v
    change res_UX.app (op ⦋0⦌) (coneU.app (op ⦋0⦌) v) =
      ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op X))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z_qc) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z_qc) (op X)).hom).app
          (op ⦋0⦌)) v at hv
    dsimp only [P_U, P_X]; rw [hv, fiberVertexFunctor_posetConeOp_unit X Z_qc v]
  have hConeD_vert : ∀ v : (qcArrow.{u} ⟶[SSet.{u + 2}] Z_qc) _⦋0⦌,
      IsFinal Z_qc.1 ((catInfinity.homVertexEquiv qcArrow.{u} Z_qc v).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) ↔ P_D (coneD.app (op ⦋0⦌) v) := by
    intro v
    have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
      (posetConeOp_restrict_least (B := B_cat) (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2)))
        ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc) hD1) (op ⦋0⦌)) v
    change res_D1.app (op ⦋0⦌) (coneD.app (op ⦋0⦌) v) =
      ((posetConeOp (B := ambientOppositeQuasicategories.{u + 1})
          (unitPosetFunctor (B := ambientOppositeQuasicategories.{u + 1}) (op qcArrow.{u}))
          (ULift.up 0) (fun i ↦ Fin.zero_le i.down) (op Z_qc) ≫
        (unitPosetFiberIso (B := ambientOppositeQuasicategories.{u + 1}) (op Z_qc) (op qcArrow.{u})).hom).app
          (op ⦋0⦌)) v at hv
    dsimp only [P_D]; rw [hv, fiberVertexFunctor_posetConeOp_unit qcArrow.{u} Z_qc v]
  let cQ : L.obj (equivalenceCore (inverseImageFunctors C_U.1 Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (componentSubcomplex F_Q P_Q : SSet.{u + 2}) :=
    (uliftCoreInverseImageIso C_U Z_qc hC_U).hom ≫
      componentSubcomplexMap coneQ (fun v hv ↦ (hConeQ_vert v).1 hv)
  let cU : L.obj (equivalenceCore (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (componentSubcomplex F_U P_U : SSet.{u + 2}) :=
    (uliftCoreInverseImageIso X Z_qc hX).hom ≫
      componentSubcomplexMap coneU (fun v hv ↦ (hConeU_vert v).1 hv)
  let cD : L.obj (equivalenceCore (pointedObjects Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1}) ⟶
      (componentSubcomplex F_D P_D : SSet.{u + 2}) :=
    (uliftCorePointedObjectsIso Z_qc).hom ≫
      componentSubcomplexMap coneD (fun v hv ↦ (hConeD_vert v).1 hv)
  let c0_map : L.obj (equivalenceCore Z_qc.1 : SSet.{u + 1}) ⟶ simplicialOvercategoryFiber c0 z :=
    L.map (equivalenceCoreMap (pointCotensorNatIso.inv.app Z_qc.1)) ≫
      (catInfinity.homIsoULiftEquivalenceCore qcPoint.{u} Z_qc).inv ≫ cone0
  have : ((show B_cat from op Z_qc) ⟶[SSet.{u + 2}] op C_U).KanComplex :=
    ambientOppositeQuasicategories_kanComplex (op Z_qc) (op C_U)
  have : ((show B_cat from op Z_qc) ⟶[SSet.{u + 2}] op X).KanComplex :=
    ambientOppositeQuasicategories_kanComplex (op Z_qc) (op X)
  have : ((show B_cat from op Z_qc) ⟶[SSet.{u + 2}] op qcArrow.{u}).KanComplex :=
    ambientOppositeQuasicategories_kanComplex (op Z_qc) (op qcArrow.{u})
  have : ((show B_cat from op Z_qc) ⟶[SSet.{u + 2}] op qcPoint.{u}).KanComplex :=
    ambientOppositeQuasicategories_kanComplex (op Z_qc) (op qcPoint.{u})
  have : (inverseImageFunctors C_U.1 Z_qc.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors C_U.1 Z_qc.1
  have : (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors X.1 Z_qc.1
  have : (pointedObjects Z_qc.1 : SSet.{u + 1}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]
    have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Z_qc.1
    exact fullSubcategory_quasicategory _
  have : (L.obj (equivalenceCore (inverseImageFunctors C_U.1 Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore (inverseImageFunctors C_U.1 Z_qc.1 : SSet.{u + 1})
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (L.obj (equivalenceCore (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1})
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (L.obj (equivalenceCore (pointedObjects Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore (pointedObjects Z_qc.1 : SSet.{u + 1})
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (L.obj (equivalenceCore Z_qc.1 : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore Z_qc.1
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (componentSubcomplex (C_U ⟶[SSet.{u + 2}] Z_qc)
      (fun v ↦ IsInverseImageFunctor (catInfinity.homVertexEquiv C_U Z_qc v)) : SSet.{u + 2}).KanComplex :=
    kanComplex_of_iso (uliftCoreInverseImageIso C_U Z_qc hC_U).symm
  have : (componentSubcomplex (X ⟶[SSet.{u + 2}] Z_qc)
      (fun v ↦ IsInverseImageFunctor (catInfinity.homVertexEquiv X Z_qc v)) : SSet.{u + 2}).KanComplex :=
    kanComplex_of_iso (uliftCoreInverseImageIso X Z_qc hX).symm
  have : (componentSubcomplex (qcArrow.{u} ⟶[SSet.{u + 2}] Z_qc)
      (fun v ↦ IsFinal Z_qc.1 ((catInfinity.homVertexEquiv qcArrow.{u} Z_qc v).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0))) : SSet.{u + 2}).KanComplex :=
    kanComplex_of_iso (uliftCorePointedObjectsIso Z_qc).symm
  have hcQ : HasSimplicialHomotopyInverse cQ :=
    hasSimplicialHomotopyInverse_comp
      (hasSimplicialHomotopyInverse_of_iso (uliftCoreInverseImageIso C_U Z_qc hC_U))
      (hasSimplicialHomotopyInverse_componentSubcomplexMap
        (hasSimplicialHomotopyInverse_posetConeOp (B := B_cat) (sqFunctor p_U U' δ_U) sqBot sqBot_le (op Z_qc))
        hPQ_inv hConeQ_vert)
  have hcU : HasSimplicialHomotopyInverse cU :=
    hasSimplicialHomotopyInverse_comp
      (hasSimplicialHomotopyInverse_of_iso (uliftCoreInverseImageIso X Z_qc hX))
      (hasSimplicialHomotopyInverse_componentSubcomplexMap
        (hasSimplicialHomotopyInverse_posetConeOp (B := B_cat)
          (edgePosetFunctor (A := qcPoint.{u}) (B := X) (SSet.const U')) ⟨0⟩ (fun i ↦ Fin.zero_le i.down) (op Z_qc))
        hPU_inv hConeU_vert)
  have hcD : HasSimplicialHomotopyInverse cD :=
    hasSimplicialHomotopyInverse_comp
      (hasSimplicialHomotopyInverse_of_iso (uliftCorePointedObjectsIso Z_qc))
      (hasSimplicialHomotopyInverse_componentSubcomplexMap
        (hasSimplicialHomotopyInverse_posetConeOp (B := B_cat)
          (edgePosetFunctor (A := qcPoint.{u}) (B := qcArrow.{u}) (stdSimplex.δ (0 : Fin 2))) ⟨0⟩
          (fun i ↦ Fin.zero_le i.down) (op Z_qc))
        hPD_inv hConeD_vert)
  have hc0 : HasSimplicialHomotopyInverse c0_map := by
    have : (L.obj (equivalenceCore Z_qc.1 : SSet.{u + 1})).KanComplex := by
      have := kanComplex_equivalenceCore Z_qc.1; exact (kanComplex_ulift_iff _).2 inferInstance
    have hCat : categoricalEquivalences c0_map := by
      refine categoricalEquivalences.comp_mem _ _ ?_ (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences.of_isIso _)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_posetConeOp_unit (B := B_cat) (op Z_qc) (op qcPoint.{u}))
          (categoricalEquivalences.of_isIso _)))
      have : IsIso (L.map (equivalenceCoreMap (pointCotensorNatIso.inv.app Z_qc.1))) :=
        inferInstanceAs (IsIso (L.map (equivalenceCoreFunctor.map (pointCotensorNatIso.inv.app Z_qc.1))))
      exact categoricalEquivalences.of_isIso _
    exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hCat
  have hSqU : cU ≫ (componentSubcomplex F_U P_U).ι ≫ res_U0 =
      L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1)) ≫ c0_map := by
    dsimp only [cU, c0_map]
    have hSqU_step1 : (uliftCoreInverseImageIso X Z_qc hX).hom ≫
        componentSubcomplexMap coneU (fun v hv ↦ (hConeU_vert v).1 hv) ≫
          (componentSubcomplex F_U P_U).ι ≫ res_U0 =
        L.map (equivalenceCoreMap (inverseImageFunctors X.1 Z_qc.1).ι) ≫
          (catInfinity.homIsoULiftEquivalenceCore X Z_qc).inv ≫ (coneU ≫ res_U0) := by
      rw [componentSubcomplexMap_ι_assoc, ← Category.assoc]
      refine (congrArg (· ≫ coneU ≫ res_U0) (uliftCoreInverseImageIso_hom_ι X Z_qc hX)).trans ?_
      rw [Category.assoc]
    rw [Category.assoc, hSqU_step1]
    refine (congrArg (L.map (equivalenceCoreMap (inverseImageFunctors X.1 Z_qc.1).ι) ≫
      (catInfinity.homIsoULiftEquivalenceCore X Z_qc).inv ≫ ·)
      (posetConeOp_edgePoset_restrict_target (Z := Z_qc) (A := qcPoint.{u}) (B := X)
        (SSet.const U'))).trans ?_
    rw [← Category.assoc ((catInfinity.homIsoULiftEquivalenceCore X Z_qc).inv),
      homIsoULiftEquivalenceCore_inv_whisker (SSet.const U')]
    simp only [← Category.assoc]
    refine congrArg (· ≫ cone0) (congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore qcPoint.{u} Z_qc).inv) ?_)
    rw [← L.map_comp, ← L.map_comp]
    refine congrArg L.map ?_
    change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
      equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
    rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_comp]
    congr 1
    dsimp only [inverseImageEvaluation]
    rw [Category.assoc, ← pre_const_comp_pointCotensorNatIso U', Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have hSqD : cD ≫ (componentSubcomplex F_D P_D).ι ≫ res_D0 =
      L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)) ≫ c0_map := by
    dsimp only [cD, c0_map]
    have hSqD_step1 : (uliftCorePointedObjectsIso Z_qc).hom ≫
        componentSubcomplexMap coneD (fun v hv ↦ (hConeD_vert v).1 hv) ≫
          (componentSubcomplex F_D P_D).ι ≫ res_D0 =
        L.map (equivalenceCoreMap (pointedObjects Z_qc.1).ι) ≫
          (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z_qc).inv ≫ (coneD ≫ res_D0) := by
      rw [componentSubcomplexMap_ι_assoc, ← Category.assoc]
      refine (congrArg (· ≫ coneD ≫ res_D0) (uliftCorePointedObjectsIso_hom_ι Z_qc)).trans ?_
      rw [Category.assoc]
    rw [Category.assoc, hSqD_step1]
    refine (congrArg (L.map (equivalenceCoreMap (pointedObjects Z_qc.1).ι) ≫
      (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z_qc).inv ≫ ·)
      (posetConeOp_edgePoset_restrict_target (Z := Z_qc) (A := qcPoint.{u}) (B := qcArrow.{u})
        (stdSimplex.δ (0 : Fin 2)))).trans ?_
    rw [← Category.assoc ((catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z_qc).inv),
      homIsoULiftEquivalenceCore_inv_whisker (A := qcPoint.{u}) (B := qcArrow.{u}) (Z := Z_qc)
        (stdSimplex.δ (0 : Fin 2))]
    simp only [← Category.assoc]
    refine congrArg (· ≫ cone0) (congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore qcPoint.{u} Z_qc).inv) ?_)
    rw [← L.map_comp, ← L.map_comp]
    refine congrArg L.map ?_
    change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
      equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
    rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_comp]
    congr 1
    dsimp only [pointedObjectsTarget]
    rw [Category.assoc, ← pre_δ_zero_comp_pointCotensorNatIso Z_qc.1, Category.assoc,
      Iso.hom_inv_id_app, Category.comp_id]
  have : (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1}).Quasicategory :=
    quasicategory_inverseImageFunctors X.1 Z_qc.1
  have : (pointedObjects Z_qc.1 : SSet.{u + 1}).Quasicategory := by
    rw [pointedObjects_eq_fullSubcategory]
    have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{u + 1}) Z_qc.1
    exact fullSubcategory_quasicategory _
  have hFibPt : Fibration (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)) :=
    (isLeftFibration_pointedObjectsTarget hZ.connectivityAmbient.exists_isFinal).fibration_equivalenceCoreMap
  have hPbSec : IsPullback
      (L.map (equivalenceCoreMap (pullback.fst (pointedObjectsTarget Z_qc.1) (inverseImageEvaluation U' Z_qc.1))))
      (L.map (equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z_qc.1) (inverseImageEvaluation U' Z_qc.1))))
      (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)))
      (L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1))) :=
    isPullback_uliftFunctor_local
      (isPullback_equivalenceCoreMap_of_fibration
        (IsPullback.of_hasPullback (pointedObjectsTarget Z_qc.1) (inverseImageEvaluation U' Z_qc.1)).flip
        hFibPt).flip
  have : Fibration (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1))) :=
    SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} _
  have hLU : nerveMap lPosetOrderU.{u + 2}.monotone.functor ≫ Q_L = qU := by
    dsimp only [Q_L, Q, qU, sqDiagram]
    rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
    refine congrArg (· ≫ _) (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  have hLD : nerveMap lPosetOrderD.{u + 2}.monotone.functor ≫ Q_L = qD := by
    dsimp only [Q_L, Q, qD, sqDiagram]
    rw [← Category.assoc, ← Category.assoc, nerveMap_comp_eq, nerveMap_comp_eq]
    refine congrArg (· ≫ _) (congrArg nerveMap ?_)
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j f ↦ ?_)
    · rcases i with ⟨i⟩; fin_cases i <;> rfl
    · rcases i with ⟨i⟩; rcases j with ⟨j⟩
      have hij : i ≤ j := (leOfHom f : ULift.up i ≤ ULift.up j)
      fin_cases i <;> fin_cases j
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
      · exact False.elim ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hij)
      · simp only [Functor.comp_map, eqToHom_refl, Category.comp_id, Category.id_comp]; rfl
  let rLU_raw : F_L ⟶ F_U :=
    simplicialOvercategoryFiberRestrict (p := Q_L) (r := qU) (nerveMap lPosetOrderU.monotone.functor) hLU z
  let rLD_raw : F_L ⟶ F_D :=
    simplicialOvercategoryFiberRestrict (p := Q_L) (r := qD) (nerveMap lPosetOrderD.monotone.functor) hLD z
  have hPbFL_raw : IsPullback rLD_raw rLU_raw res_D0 res_U0 :=
    fiberPsi_LPoset_isPullback (Z_qc := Z_qc) p_U U' δ_U
  have hPL_eq : ∀ w : F_L _⦋0⦌, P_L w ↔ P_D (rLD_raw.app (op ⦋0⦌) w) ∧ P_U (rLU_raw.app (op ⦋0⦌) w) := by
    intro w
    have h1 : rLU_raw ≫ res_UX = res_LX :=
      (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
    have h2 : rLD_raw ≫ res_D1 = res_L1 :=
      (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
        (simplicialOvercategoryFiberRestrict_congr (by
          apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
          apply nerve.ext_of_isThin; funext i; fin_cases i; rfl) _ _)
    have hw1 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) w
    have hw2 := ConcreteCategory.congr_hom (NatTrans.congr_app h2 (op ⦋0⦌)) w
    dsimp only [P_L, P_D, P_U, P_X]
    change (IsInverseImageFunctor _ ∧ IsFinal _ _) ↔
      (IsFinal Z_qc.1 ((fiberVertexFunctor qcArrow.{u} Z_qc ((rLD_raw ≫ res_D1).app (op ⦋0⦌) w)).app (op ⦋0⦌) _) ∧
       IsInverseImageFunctor (fiberVertexFunctor X Z_qc ((rLU_raw ≫ res_UX).app (op ⦋0⦌) w)))
    rw [hw1, hw2, and_comm]
  let eFL := componentSubcomplexPullbackIso hPbFL_raw hPL_eq
  have : Mono (SSet.const (nerveEquiv.symm (ULift.up (1 : Fin 2))) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve (ULift.{u + 2} (Fin 2))) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRF_D0 : IsRightFibration res_D0 := isRightFibration_simplicialOvercategoryFiberRestrict _ _ _
  have : Fibration res_D0 := fibration_of_rightFibrations_of_kanComplex res_D0
    ((isRightFibration_iff_rightFibrations _).1 hRF_D0)
  have : Fibration ((componentSubcomplex F_D P_D).ι ≫ res_D0) := by
    have hMapT : ∀ e : F_D _⦋0⦌, P_D e → True := fun _ _ ↦ trivial
    have hFibM : Fibration (componentSubcomplexMap (PB := fun _ ↦ True) res_D0 hMapT) :=
      fibration_componentSubcomplexMap (PB := fun _ ↦ True) hPD_inv hMapT
    let eTop : (componentSubcomplex (simplicialOvercategoryFiber c0 z) (fun _ ↦ True) : SSet.{u + 2}) ≅
        simplicialOvercategoryFiber c0 z :=
      { hom := (componentSubcomplex _ _).ι
        inv := Subcomplex.lift (𝟙 _) (by rw [range_le_componentSubcomplex_iff]; intro _; trivial)
        hom_inv_id := by
          apply (cancel_mono (componentSubcomplex _ _).ι).1
          rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]
        inv_hom_id := Subcomplex.lift_ι _ _ }
    have hEq : (componentSubcomplex F_D P_D).ι ≫ res_D0 =
        componentSubcomplexMap (PB := fun _ ↦ True) res_D0 hMapT ≫ eTop.hom :=
      (componentSubcomplexMap_ι (PB := fun _ ↦ True) res_D0 hMapT).symm
    rw [hEq]
    have : IsIso eTop.hom := eTop.isIso_hom
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
        ((SSet.modelCategoryQuillen.fibration_iff _).1 hFibM)
        (SSet.modelCategoryQuillen.J.rlp.of_isIso eTop.hom))
  have : (L.obj (equivalenceCore (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore (inverseImageFunctors X.1 Z_qc.1 : SSet.{u + 1})
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (L.obj (equivalenceCore (pointedObjects Z_qc.1 : SSet.{u + 1}) : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore (pointedObjects Z_qc.1 : SSet.{u + 1})
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (L.obj (equivalenceCore Z_qc.1 : SSet.{u + 1})).KanComplex := by
    have := kanComplex_equivalenceCore Z_qc.1
    exact (kanComplex_ulift_iff _).2 inferInstance
  let cL_pb := pullback.map
    (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)))
    (L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1)))
    ((componentSubcomplex F_D P_D).ι ≫ res_D0)
    ((componentSubcomplex F_U P_U).ι ≫ res_U0)
    cD cU c0_map hSqD.symm hSqU.symm
  have hcL_pb : HasSimplicialHomotopyInverse cL_pb :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans cU cD c0_map hSqU hSqD hcU hcD hc0
  have : (L.obj (equivalenceCore (sectionPairs U' Z_qc.1) : SSet.{u + 1})).KanComplex := by
    have : (sectionPairs U' Z_qc.1).Quasicategory := quasicategory_sectionPairs hZ U'
    have := kanComplex_equivalenceCore (sectionPairs U' Z_qc.1)
    exact (kanComplex_ulift_iff _).2 inferInstance
  have : (pullback (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)))
      (L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1)))).KanComplex :=
    kanComplex_of_iso hPbSec.isoPullback.symm
  have : (pullback ((componentSubcomplex F_D P_D).ι ≫ res_D0)
      ((componentSubcomplex F_U P_U).ι ≫ res_U0)).KanComplex :=
    kanComplex_of_iso eFL.symm
  let cL : L.obj (equivalenceCore (sectionPairs U' Z_qc.1) : SSet.{u + 1}) ⟶
      (componentSubcomplex F_L P_L : SSet.{u + 2}) :=
    hPbSec.isoPullback.hom ≫ cL_pb ≫ eFL.inv
  have hcL : HasSimplicialHomotopyInverse cL :=
    hasSimplicialHomotopyInverse_comp
      (hasSimplicialHomotopyInverse_of_iso hPbSec.isoPullback)
      (hasSimplicialHomotopyInverse_comp hcL_pb (hasSimplicialHomotopyInverse_of_iso eFL.symm))
  let Ψ := componentSubcomplexMap res_QL hMapQL
  have hMapFst : cL_pb ≫ pullback.fst ((componentSubcomplex F_D P_D).ι ≫ res_D0)
      ((componentSubcomplex F_U P_U).ι ≫ res_U0) =
      pullback.fst (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)))
        (L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1))) ≫ cD :=
    pullback.lift_fst _ _ _
  have hMapSnd : cL_pb ≫ pullback.snd ((componentSubcomplex F_D P_D).ι ≫ res_D0)
      ((componentSubcomplex F_U P_U).ι ≫ res_U0) =
      pullback.snd (L.map (equivalenceCoreMap (pointedObjectsTarget Z_qc.1)))
        (L.map (equivalenceCoreMap (inverseImageEvaluation U' Z_qc.1))) ≫ cU :=
    pullback.lift_snd _ _ _
  have hSquare : L.map (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1)) ≫ cL = cQ ≫ Ψ := by
    apply (cancel_mono eFL.hom).1
    have hL_simp : (L.map (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1)) ≫ cL) ≫ eFL.hom =
        L.map (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1)) ≫ hPbSec.isoPullback.hom ≫ cL_pb := by
      dsimp only [cL]
      rw [Category.assoc, Category.assoc, Category.assoc, eFL.inv_hom_id, Category.comp_id]
    rw [hL_simp]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hMapFst,
        IsPullback.isoPullback_hom_fst_assoc, ← L.map_comp_assoc]
      have hFst : equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1) ≫
          equivalenceCoreMap (pullback.fst (pointedObjectsTarget Z_qc.1) (inverseImageEvaluation U' Z_qc.1)) =
          equivalenceCoreMap (inverseImagePointedEvaluation δ_U ho_U Z_qc.1) := by
        change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ = _
        rw [← equivalenceCoreFunctor.map_comp, sectionComparison_fst]; rfl
      rw [hFst]
      apply (cancel_mono (componentSubcomplex F_D P_D).ι).1
      rw [Category.assoc, Category.assoc, Category.assoc]
      have hEFst : eFL.hom ≫ pullback.fst _ _ ≫ (componentSubcomplex F_D P_D).ι =
          (componentSubcomplex F_L P_L).ι ≫ rLD_raw := by
        dsimp only [eFL, componentSubcomplexPullbackIso]
        rw [IsPullback.isoPullback_hom_fst_assoc, componentSubcomplexMap_ι]
      rw [Category.assoc (cQ ≫ Ψ), hEFst, Category.assoc cQ, componentSubcomplexMap_ι_assoc]
      have hLHS_D : L.map (equivalenceCoreMap (inverseImagePointedEvaluation δ_U ho_U Z_qc.1)) ≫
          cD ≫ (componentSubcomplex F_D P_D).ι =
          L.map (equivalenceCoreMap (inverseImagePointedEvaluation δ_U ho_U Z_qc.1)) ≫
            (L.map (equivalenceCoreMap (pointedObjects Z_qc.1).ι) ≫
              (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z_qc).inv) ≫ coneD := by
        dsimp only [cD]
        refine congrArg (L.map (equivalenceCoreMap (inverseImagePointedEvaluation δ_U ho_U Z_qc.1)) ≫ ·) ?_
        exact (Category.assoc _ _ _).trans
          ((congrArg ((uliftCorePointedObjectsIso Z_qc).hom ≫ ·) (componentSubcomplexMap_ι coneD _)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ coneD) (uliftCorePointedObjectsIso_hom_ι Z_qc))))
      have hRHS_D : cQ ≫ (componentSubcomplex F_Q P_Q).ι ≫ res_QL ≫ rLD_raw =
          (L.map (equivalenceCoreMap (inverseImageFunctors C_U.1 Z_qc.1).ι) ≫
            (catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv) ≫ coneQ ≫ res_QL ≫ rLD_raw := by
        dsimp only [cQ]
        exact (Category.assoc _ _ _).trans
          ((congrArg ((uliftCoreInverseImageIso C_U Z_qc hC_U).hom ≫ ·)
            (componentSubcomplexMap_ι_assoc coneQ _ (res_QL ≫ rLD_raw))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ coneQ ≫ res_QL ≫ rLD_raw) (uliftCoreInverseImageIso_hom_ι C_U Z_qc hC_U))))
      refine hLHS_D.trans (Eq.symm (hRHS_D.trans ?_))
      have hQL_D : res_QL ≫ rLD_raw =
          simplicialOvercategoryFiberRestrict (p := Q) (r := qD)
            (nerveMap (lPosetOrderD.monotone.functor ⋙ lPosetToSq.monotone.functor))
            (by rw [← nerveMap_comp_eq, Category.assoc]; exact hLD) z :=
        (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
          (simplicialOvercategoryFiberRestrict_congr (nerveMap_comp_eq _ _) _ _)
      rw [Category.assoc, Category.assoc]
      refine (congrArg (L.map (equivalenceCoreMap (inverseImageFunctors C_U.1 Z_qc.1).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv ≫ ·)
        ((congrArg (coneQ ≫ ·) hQL_D).trans (posetConeOp_sqFunctor_restrict_D (Z := Z_qc) p_U U' δ_U))).trans ?_
      rw [← Category.assoc ((catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv),
        homIsoULiftEquivalenceCore_inv_whisker (A := qcArrow.{u}) (B := C_U) (Z := Z_qc)
          (SSet.yonedaEquiv.symm δ_U.edge)]
      simp only [← Category.assoc]
      refine congrArg (· ≫ coneD) (congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore qcArrow.{u} Z_qc).inv) ?_)
      rw [← L.map_comp, ← L.map_comp]
      refine congrArg L.map ?_
      change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
        equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_comp,
        inverseImagePointedEvaluation_ι]
    · rw [Category.assoc, Category.assoc, hMapSnd,
        IsPullback.isoPullback_hom_snd_assoc, ← L.map_comp_assoc]
      have hSnd : equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1) ≫
          equivalenceCoreMap (pullback.snd (pointedObjectsTarget Z_qc.1) (inverseImageEvaluation U' Z_qc.1)) =
          equivalenceCoreMap (inverseImageRestriction hp_U Z_qc.1) := by
        change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ = _
        rw [← equivalenceCoreFunctor.map_comp, sectionComparison_snd]; rfl
      rw [hSnd]
      apply (cancel_mono (componentSubcomplex F_U P_U).ι).1
      rw [Category.assoc, Category.assoc, Category.assoc]
      have hESnd : eFL.hom ≫ pullback.snd _ _ ≫ (componentSubcomplex F_U P_U).ι =
          (componentSubcomplex F_L P_L).ι ≫ rLU_raw := by
        dsimp only [eFL, componentSubcomplexPullbackIso]
        rw [IsPullback.isoPullback_hom_snd_assoc, componentSubcomplexMap_ι]
      rw [Category.assoc (cQ ≫ Ψ), hESnd, Category.assoc cQ, componentSubcomplexMap_ι_assoc]
      have hLHS_U : L.map (equivalenceCoreMap (inverseImageRestriction hp_U Z_qc.1)) ≫
          cU ≫ (componentSubcomplex F_U P_U).ι =
          L.map (equivalenceCoreMap (inverseImageRestriction hp_U Z_qc.1)) ≫
            (L.map (equivalenceCoreMap (inverseImageFunctors X.1 Z_qc.1).ι) ≫
              (catInfinity.homIsoULiftEquivalenceCore X Z_qc).inv) ≫ coneU := by
        dsimp only [cU]
        refine congrArg (L.map (equivalenceCoreMap (inverseImageRestriction hp_U Z_qc.1)) ≫ ·) ?_
        exact (Category.assoc _ _ _).trans
          ((congrArg ((uliftCoreInverseImageIso X Z_qc hX).hom ≫ ·) (componentSubcomplexMap_ι coneU _)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ coneU) (uliftCoreInverseImageIso_hom_ι X Z_qc hX))))
      have hRHS_U : cQ ≫ (componentSubcomplex F_Q P_Q).ι ≫ res_QL ≫ rLU_raw =
          (L.map (equivalenceCoreMap (inverseImageFunctors C_U.1 Z_qc.1).ι) ≫
            (catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv) ≫ coneQ ≫ res_QL ≫ rLU_raw := by
        dsimp only [cQ]
        exact (Category.assoc _ _ _).trans
          ((congrArg ((uliftCoreInverseImageIso C_U Z_qc hC_U).hom ≫ ·)
            (componentSubcomplexMap_ι_assoc coneQ _ (res_QL ≫ rLU_raw))).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ coneQ ≫ res_QL ≫ rLU_raw) (uliftCoreInverseImageIso_hom_ι C_U Z_qc hC_U))))
      refine hLHS_U.trans (Eq.symm (hRHS_U.trans ?_))
      have hQL_U : res_QL ≫ rLU_raw =
          simplicialOvercategoryFiberRestrict (p := Q) (r := qU)
            (nerveMap (lPosetOrderU.monotone.functor ⋙ lPosetToSq.monotone.functor))
            (by rw [← nerveMap_comp_eq, Category.assoc]; exact hLU) z :=
        (simplicialOvercategoryFiberRestrict_comp _ _ _ _).trans
          (simplicialOvercategoryFiberRestrict_congr (nerveMap_comp_eq _ _) _ _)
      rw [Category.assoc, Category.assoc]
      refine (congrArg (L.map (equivalenceCoreMap (inverseImageFunctors C_U.1 Z_qc.1).ι) ≫
        (catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv ≫ ·)
        ((congrArg (coneQ ≫ ·) hQL_U).trans (posetConeOp_sqFunctor_restrict_U (Z := Z_qc) p_U U' δ_U))).trans ?_
      rw [← Category.assoc ((catInfinity.homIsoULiftEquivalenceCore C_U Z_qc).inv),
        homIsoULiftEquivalenceCore_inv_whisker (A := X) (B := C_U) (Z := Z_qc) p_U]
      simp only [← Category.assoc]
      refine congrArg (· ≫ coneU) (congrArg (· ≫ (catInfinity.homIsoULiftEquivalenceCore X Z_qc).inv) ?_)
      rw [← L.map_comp, ← L.map_comp]
      refine congrArg L.map ?_
      change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
        equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
      rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_comp,
        inverseImageRestriction_ι]
  have hSecCat : categoricalEquivalences (L.map (equivalenceCoreMap (sectionComparison hp_U δ_U ho_U Z_qc.1))) :=
    categoricalEquivalences.of_precomp (lTopHomIso (LTopStrict.of hC_U) Z).hom _
      (categoricalEquivalences.of_isIso _) hClass
  have hΨ_cat : categoricalEquivalences Ψ := by
    have hcQ_cat := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hcQ
    have hcL_cat := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hcL
    have hComp : categoricalEquivalences (cQ ≫ Ψ) := by
      rw [← hSquare]
      exact categoricalEquivalences.comp_mem _ _ hSecCat hcL_cat
    exact categoricalEquivalences.of_precomp cQ Ψ hcQ_cat hComp
  have hΨ_hi : HasSimplicialHomotopyInverse Ψ :=
    (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1 hΨ_cat
  refine ⟨hΨ_hi, fun hComm φ ↦ ?_⟩
  have : Mono (SSet.const (nerveEquiv.symm sqTopRight.{u + 2}) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve SqPoset.{u + 2}) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono (SSet.const (nerveEquiv.symm (lPosetOrderU.{u + 2} ⟨0⟩)) :
      (Δ[0] : SSet.{u + 2}) ⟶ nerve LPoset.{u + 2}) :=
    ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hRF_QX : IsRightFibration res_QX := isRightFibration_simplicialOvercategoryFiberRestrict _ _ _
  have hRF_LX : IsRightFibration res_LX := isRightFibration_simplicialOvercategoryFiberRestrict _ _ _
  have : Fibration res_QX := fibration_of_rightFibrations_of_kanComplex res_QX
    ((isRightFibration_iff_rightFibrations _).1 hRF_QX)
  have : Fibration res_LX := fibration_of_rightFibrations_of_kanComplex res_LX
    ((isRightFibration_iff_rightFibrations _).1 hRF_LX)
  have : Fibration (componentSubcomplexMap res_QX hMapQX) :=
    fibration_componentSubcomplexMap hPQ_inv hMapQX
  have : Fibration (componentSubcomplexMap res_LX hMapLX) :=
    fibration_componentSubcomplexMap hPL_inv hMapLX
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanFibrations Ψ hComm (SSet.const φ) hΨ_hi

end FiberPsi

end

end HigherToposTheory.EtaleSliceFullFaithfulness
