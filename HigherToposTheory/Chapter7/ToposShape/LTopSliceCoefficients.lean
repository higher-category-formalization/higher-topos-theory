module

public import HigherToposTheory.Chapter7.ToposShape.LTopCoefficientFibrations

import HigherToposTheory.Chapter1.MappingSpaces
import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter2.SubcategoryMappingSpaces
import HigherToposTheory.Chapter3.CatInfinityOppositeInvolution
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter5.CocartesianClassifyingFunctors
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter5.ArrowLimits
import HigherToposTheory.Chapter5.IdempotentCompletionKappaColimits
import HigherToposTheory.Chapter5.PresentableSubcategories
import HigherToposTheory.Chapter5.RightExact
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.LTopSubcategory
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.ToposShape.UniversalClassifierIdentityCoeff
import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Slice-to-coefficient zigzag over `LTopᵒᵖ`

For every `u`-small ∞-topos `X`, this module establishes a `RightFibrationZigzag` over
`(LTop.{u}).op` between the point overcategory `(LTop.{u}.op)_{/ v_X^op}` and the inverse-image
coefficient right fibration `lTopInverseImageCoeffProj X : lTopInverseImageCoeffSub X ⟶ LTopᵒᵖ`
(`rightFibrationZigzag_overcategory_lTopInverseImageCoeff`).

When `X = spaces.{u}`, initiality of `spacesLTopVertex` in `LTop.{u}` (HTT Proposition 6.3.4.1)
immediately implies that `lTopInverseImageCoeffProj spaces.{u}` is a trivial Kan fibration
(`trivialKanFibrations_lTopInverseImageCoeff_spaces`).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.ToposShape

noncomputable section

private local instance instOpFunctorIsEquivLTopSlice : SSet.opFunctor.{u + 2}.IsEquivalence :=
  SSet.opEquivalence.isEquivalence_functor

/-! ### Vertices of `LTop` and `LTopᵒᵖ` -/

/-- The vertex of `LTop.{u}` represented by a `u`-small ∞-topos `X`. -/
@[expose] def lTopVertex (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :
    (LTop.{u} : SSet.{u + 2}) _⦋0⦌ :=
  ⟨catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩,
    (mem_LTop_vertex_iff _).2 (by simpa using hX)⟩

/-- The vertex of `(LTop.{u}).op` represented by a `u`-small ∞-topos `X`. -/
@[expose] def lTopOpVertex (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :
    (LTop.{u} : SSet.{u + 2}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (lTopVertex X hX)

theorem lTopVertex_spaces :
    lTopVertex spaces.{u} isInfinityTopos_spaces.{u} = spacesLTopVertex.{u} := by
  apply Subtype.ext
  rfl

/-! ### General right-fibration and Kan-complex helpers -/

private theorem kanComplex_of_iso {A B : SSet.{v}} [A.KanComplex] (e : A ≅ B) : B.KanComplex := by
  apply (kanComplex_iff_hornFilling B).2
  intro n i f
  obtain ⟨l, hl⟩ := (kanComplex_iff_hornFilling A).1 inferInstance n i (f ≫ e.inv)
  exact ⟨l ≫ e.hom, by rw [← Category.assoc, hl, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

private theorem categoricalEquivalences_overEdgeToTarget_of_invStruct_local {X : SSet.{v}}
    [X.Quasicategory] (e : (Δ[1] : SSet.{v}) ⟶ X)
    (he : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    SSet.categoricalEquivalences (overEdgeToTarget e) := by
  have sliceRestrComp {A B D : SSet.{v}} (i : A ⟶ B) (j : B ⟶ D) (p : D ⟶ X) {r : A ⟶ X}
      (h : i ≫ (j ≫ p) = r) :
      simplicialOvercategoryRestrict j (p := p) rfl ≫
        simplicialOvercategoryRestrict i (p := j ≫ p) h =
      simplicialOvercategoryRestrict (i ≫ j) (p := p) ((Category.assoc _ _ _).trans h) := by
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryRestrict j (p := p) rfl),
      simplicialOvercategoryHomEquiv_restrict,
      ← Category.id_comp (simplicialOvercategoryRestrict (i ≫ j) (p := p) ((Category.assoc _ _ _).trans h)),
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      prod_comp, Category.id_comp]
  let j : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  obtain ⟨p, hp⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension e).1 he
  change j ≫ p = e at hp
  subst e
  let r := simplicialOvercategoryRestrict j (p := p) rfl
  have trivial (i : Fin 2) (hl : leftAnodyneExtensions (stdSimplex.δ i ≫ j))
      (v : (Δ[0] : SSet.{v}) ⟶ X) (hv : stdSimplex.δ i ≫ (j ≫ p) = v) :
      SSet.categoricalEquivalences (r ≫ simplicialOvercategoryRestrict (stdSimplex.δ i) hv) := by
    rw [sliceRestrComp]
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    let h := (Category.assoc (stdSimplex.δ i) j p).trans hv
    have hh {w : (Δ[0] : SSet.{v}) ⟶ X} (hw : (stdSimplex.δ i ≫ j) ≫ p = w) :
        trivialKanFibrations (simplicialOvercategoryRestrict (stdSimplex.δ i ≫ j) (p := p) hw) := by
      subst w
      exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _ hl _
    exact hh h
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ j = SSet.const coherentIso.x₀ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ j = SSet.const coherentIso.x₁ := by
    dsimp only [j]
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero]
  have hs : SSet.categoricalEquivalences (r ≫ overEdgeToSource (j ≫ p)) :=
    trivial 1 (h₀.symm ▸ (coherentIso.sourceInclusion_eq_const ▸ leftAnodyneExtensions_coherentSource))
      _ (edgeVertex_δ_one (j ≫ p))
  have hr := SSet.categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_overEdgeToSource (j ≫ p)) hs
  exact SSet.categoricalEquivalences.of_precomp _ _ hr
    (trivial 0 (h₁.symm ▸ leftAnodyneExtensions_coherentTarget) _ (edgeVertex_δ_zero (j ≫ p)))

private def edgeClassComparison (X : SSet.{v}) [X.Quasicategory] :
    X.HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
    (fun _ ↦ Truncated.HomotopyCategory₂.homMk_id _)
    (fun h ↦ h.homotopyCategory₂_fac)

private theorem hasSimplicialHomotopyInverse_comp_v {X Y Z : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  let U : KanHomotopyCategory.{v} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{v} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{v} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  have : IsIso (KanHomotopyCategory.classOf (X := V) (Y := W) g) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := W),
    KanHomotopyCategory.classOf_comp (Y := V)]
  infer_instance

private theorem hasSimplicialHomotopyInverse_of_comp_left_v {X Y Z : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : HasSimplicialHomotopyInverse f) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse g := by
  let U : KanHomotopyCategory.{v} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{v} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{v} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  have hComp : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f ≫
      KanHomotopyCategory.classOf (X := V) (Y := W) g) := by
    rw [← KanHomotopyCategory.classOf_comp (Y := V)]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hfg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := V) (Y := W)]
  exact IsIso.of_isIso_comp_left (KanHomotopyCategory.classOf (X := U) (Y := V) f) _

private theorem hasSimplicialHomotopyInverse_of_comp_right_v {X Y Z : SSet.{v}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : HasSimplicialHomotopyInverse g) (hfg : HasSimplicialHomotopyInverse (f ≫ g)) :
    HasSimplicialHomotopyInverse f := by
  let U : KanHomotopyCategory.{v} := ⟨X, inferInstance⟩
  let V : KanHomotopyCategory.{v} := ⟨Y, inferInstance⟩
  let W : KanHomotopyCategory.{v} := ⟨Z, inferInstance⟩
  have : IsIso (KanHomotopyCategory.classOf (X := V) (Y := W) g) :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hg
  have hComp : IsIso (KanHomotopyCategory.classOf (X := U) (Y := V) f ≫
      KanHomotopyCategory.classOf (X := V) (Y := W) g) := by
    rw [← KanHomotopyCategory.classOf_comp (Y := V)]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hfg
  rw [← KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V)]
  exact IsIso.of_isIso_comp_right _ (KanHomotopyCategory.classOf (X := V) (Y := W) g)

private theorem rightFibrationPointwiseEquivalence_baseChange {S T : SSet.{v}} (b : T ⟶ S)
    {P Q : Over S} (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom)
    {f : P ⟶ Q} (hf : RightFibrationPointwiseEquivalence f) :
    RightFibrationPointwiseEquivalence ((Over.pullback b).map f) := by
  intro t
  have hP' : rightFibrations (pullback.snd P.hom b) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback P.hom b) hP
  have hQ' : rightFibrations (pullback.snd Q.hom b) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom b) hQ
  let eP := pullbackLeftPullbackSndIso P.hom b t
  let eQ := pullbackLeftPullbackSndIso Q.hom b t
  have hfac : ((Over.pullback t).map ((Over.pullback b).map f)).left ≫ eQ.hom =
      eP.hom ≫ ((Over.pullback (t ≫ b)).map f).left := by
    apply pullback.hom_ext
    · change (((Over.pullback t).map ((Over.pullback b).map f)).left ≫ eQ.hom) ≫
          pullback.fst Q.hom (t ≫ b) =
        (eP.hom ≫ ((Over.pullback (t ≫ b)).map f).left) ≫ pullback.fst Q.hom (t ≫ b)
      simp [eP, eQ, pullbackLeftPullbackSndIso]
    · change (((Over.pullback t).map ((Over.pullback b).map f)).left ≫ eQ.hom) ≫
          pullback.snd Q.hom (t ≫ b) =
        (eP.hom ≫ ((Over.pullback (t ≫ b)).map f).left) ≫ pullback.snd Q.hom (t ≫ b)
      simp [eP, eQ, pullbackLeftPullbackSndIso]
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback P.hom (t ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hP _
  have : (pullback Q.hom (t ≫ b)).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ _
  have : (pullback (pullback.snd P.hom b) t).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hP' _
  have : (pullback (pullback.snd Q.hom b) t).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hQ' _
  have : ((Over.pullback t).obj ((Over.pullback b).obj P)).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hP' _
  have : ((Over.pullback t).obj ((Over.pullback b).obj Q)).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ hQ' _
  have h1 : HasSimplicialHomotopyInverse
      (((Over.pullback t).map ((Over.pullback b).map f)).left ≫ eQ.hom) := by
    rw [hfac]
    exact hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso eP.hom) (hf (t ≫ b))
  have h2 := hasSimplicialHomotopyInverse_comp_v h1 (hasSimplicialHomotopyInverse_of_isIso eQ.inv)
  have hsimp : (((Over.pullback t).map ((Over.pullback b).map f)).left ≫ eQ.hom) ≫ eQ.inv =
      vertexFiberMap (pullback.snd P.hom b) (pullback.snd Q.hom b)
        ((Over.pullback b).map f).left (Over.w ((Over.pullback b).map f)) t := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]; rfl
  rwa [hsimp] at h2

private theorem rightFibrationPointwiseEquivalence_comp {S : SSet.{v}} {P Q R : Over S}
    (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom) (hR : rightFibrations R.hom)
    {f : P ⟶ Q} {g : Q ⟶ R}
    (hf : RightFibrationPointwiseEquivalence f) (hg : RightFibrationPointwiseEquivalence g) :
    RightFibrationPointwiseEquivalence (f ≫ g) := by
  intro t
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback P.hom t).KanComplex := kanComplex_pullback_of_rightFibrations _ hP _
  have : (pullback Q.hom t).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ _
  have : (pullback R.hom t).KanComplex := kanComplex_pullback_of_rightFibrations _ hR _
  have hcomp : vertexFiberMap P.hom R.hom (f ≫ g).left (Over.w (f ≫ g)) t =
      vertexFiberMap P.hom Q.hom f.left (Over.w f) t ≫
        vertexFiberMap Q.hom R.hom g.left (Over.w g) t := by
    change ((Over.pullback t).map (f ≫ g)).left =
      ((Over.pullback t).map f).left ≫ ((Over.pullback t).map g).left
    rw [(Over.pullback t).map_comp]; rfl
  rw [hcomp]
  exact hasSimplicialHomotopyInverse_comp_v (hf t) (hg t)

private theorem rightFibrationPointwiseEquivalence_of_iso {S : SSet.{v}} {P Q : Over S}
    (e : P ≅ Q) : RightFibrationPointwiseEquivalence e.hom := by
  intro t
  have hEq : vertexFiberMap P.hom Q.hom e.hom.left (Over.w e.hom) t =
      ((Over.pullback t).map e.hom).left := rfl
  rw [hEq]
  have : IsIso ((Over.pullback t).map e.hom).left :=
    inferInstanceAs (IsIso ((Over.forget _).mapIso ((Over.pullback t).mapIso e)).hom)
  exact hasSimplicialHomotopyInverse_of_isIso _

private theorem rightFibrationPointwiseEquivalence_coefficientProjectionPost_of_iso
    {S : SSet.{v}} (K : SSet.{v}) {Z₁ Z₂ : MarkedSSetOver S}
    (h₁ : MarkedSSet.markedAnodyne.rlp Z₁.hom) (h₂ : MarkedSSet.markedAnodyne.rlp Z₂.hom)
    (e : Z₁ ≅ Z₂) :
    RightFibrationPointwiseEquivalence (coefficientProjectionPost K e.hom) := by
  intro s
  have hNat := coefficientFiberCoreIso_natural_post K h₁ h₂ e.hom s
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback (MarkedSSet.coefficientProjection K Z₁) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₁ h₁) _
  have : (pullback (MarkedSSet.coefficientProjection K Z₂) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₂ h₂) _
  have : ((Over.pullback s).obj (Over.mk (MarkedSSet.coefficientProjection K Z₁))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₁ h₁) _
  have : ((Over.pullback s).obj (Over.mk (MarkedSSet.coefficientProjection K Z₂))).left.KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₂ h₂) _
  have : (pullback (Over.mk (MarkedSSet.coefficientProjection K Z₁)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₁ h₁) _
  have : (pullback (Over.mk (MarkedSSet.coefficientProjection K Z₂)).hom s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (MarkedSSet.rightFibrations_coefficientProjection K Z₂ h₂) _
  have : (equivalenceCore ((ihom K).obj (pullback Z₁.hom.hom s)) : SSet.{v}).KanComplex :=
    kanComplex_of_iso (coefficientFiberCoreIso K Z₁ h₁ s)
  have : (equivalenceCore ((ihom K).obj (pullback Z₂.hom.hom s)) : SSet.{v}).KanComplex :=
    kanComplex_of_iso (coefficientFiberCoreIso K Z₂ h₂ s)
  let fibIso : pullback Z₁.hom.hom s ≅ pullback Z₂.hom.hom s :=
    { hom := pullback.lift (pullback.fst Z₁.hom.hom s ≫ e.hom.left.hom) (pullback.snd Z₁.hom.hom s)
        (by rw [Category.assoc, ← MarkedSSet.comp_hom, Over.w e.hom, pullback.condition])
      inv := pullback.lift (pullback.fst Z₂.hom.hom s ≫ e.inv.left.hom) (pullback.snd Z₂.hom.hom s)
        (by rw [Category.assoc, ← MarkedSSet.comp_hom, Over.w e.inv, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            ← MarkedSSet.comp_hom, ← Over.comp_left, e.hom_inv_id, Over.id_left,
            MarkedSSet.id_hom, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            ← MarkedSSet.comp_hom, ← Over.comp_left, e.inv_hom_id, Over.id_left,
            MarkedSSet.id_hom, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp] }
  have hMapIso : IsIso (equivalenceCoreMap ((ihom K).map fibIso.hom)) := by
    refine ⟨⟨equivalenceCoreMap ((ihom K).map fibIso.inv), ?_, ?_⟩⟩
    · apply (cancel_mono (equivalenceCore _).ι).1
      rw [Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc,
        ← CategoryTheory.Functor.map_comp, fibIso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
    · apply (cancel_mono (equivalenceCore _).ι).1
      rw [Category.assoc, equivalenceCoreMap_ι, equivalenceCoreMap_ι_assoc,
        ← CategoryTheory.Functor.map_comp, fibIso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.comp_id, Category.id_comp]
  have hEq : ((Over.pullback s).map (coefficientProjectionPost K e.hom)).left ≫
      (coefficientFiberCoreIso K Z₂ h₂ s).hom =
      (coefficientFiberCoreIso K Z₁ h₁ s).hom ≫ equivalenceCoreMap ((ihom K).map fibIso.hom) := hNat
  have h1 : HasSimplicialHomotopyInverse
      (((Over.pullback s).map (coefficientProjectionPost K e.hom)).left ≫
        (coefficientFiberCoreIso K Z₂ h₂ s).hom) := by
    rw [hEq]
    exact hasSimplicialHomotopyInverse_comp_v
      (hasSimplicialHomotopyInverse_of_isIso (coefficientFiberCoreIso K Z₁ h₁ s).hom)
      (hasSimplicialHomotopyInverse_of_isIso (equivalenceCoreMap ((ihom K).map fibIso.hom)))
  exact hasSimplicialHomotopyInverse_of_comp_right_v
    (hasSimplicialHomotopyInverse_of_isIso (coefficientFiberCoreIso K Z₂ h₂ s).hom) h1

/-- Strict fiber of a `vertexSubcomplex` of `P.hom : P.left ⟶ S` over `t : Δ[0] ⟶ S` is
canonically isomorphic to the `vertexSubcomplex` of the fiber `pullback P.hom t`. -/
private def vertexSubcomplexPullbackIso {S : SSet.{v}} {P : Over S}
    (Pred : P.left _⦋0⦌ → Prop) (t : (Δ[0] : SSet.{v}) ⟶ S) :
    pullback ((vertexSubcomplex P.left Pred).ι ≫ P.hom) t ≅
      (vertexSubcomplex (pullback P.hom t)
        (fun x ↦ Pred ((pullback.fst P.hom t).app (op ⦋0⦌) x)) : SSet.{v}) := by
  let V := vertexSubcomplex P.left Pred
  let W := vertexSubcomplex (pullback P.hom t) (fun x ↦ Pred ((pullback.fst P.hom t).app (op ⦋0⦌) x))
  let liftToP : pullback (V.ι ≫ P.hom) t ⟶ pullback P.hom t :=
    pullback.lift (pullback.fst (V.ι ≫ P.hom) t ≫ V.ι) (pullback.snd (V.ι ≫ P.hom) t)
      (by rw [Category.assoc, pullback.condition])
  have h1 : Subcomplex.range liftToP ≤ W := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
    rw [NatTrans.naturality_apply (pullback.fst P.hom t) k.op]
    have hfst : liftToP ≫ pullback.fst P.hom t = pullback.fst (V.ι ≫ P.hom) t ≫ V.ι :=
      pullback.lift_fst _ _ _
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op d)) σ
    change (pullback.fst P.hom t).app (op d) (liftToP.app (op d) σ) =
      V.ι.app (op d) ((pullback.fst (V.ι ≫ P.hom) t).app (op d) σ) at happ
    rw [happ]
    exact ((pullback.fst (V.ι ≫ P.hom) t).app (op d) σ).property k
  let toW : pullback (V.ι ≫ P.hom) t ⟶ (W : SSet.{v}) := Subcomplex.lift liftToP h1
  have h2 : Subcomplex.range (W.ι ≫ pullback.fst P.hom t) ≤ V := by
    rintro d _ ⟨σ, rfl⟩ k
    change Pred (P.left.map k.op ((pullback.fst P.hom t).app d σ.val))
    rw [← NatTrans.naturality_apply (pullback.fst P.hom t) k.op σ.val]
    exact σ.property k
  let fromW : (W : SSet.{v}) ⟶ pullback (V.ι ≫ P.hom) t :=
    pullback.lift (Subcomplex.lift (W.ι ≫ pullback.fst P.hom t) h2)
      (W.ι ≫ pullback.snd P.hom t) (by
        rw [Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc, pullback.condition])
  refine { hom := toW, inv := fromW, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply pullback.hom_ext
    · apply (cancel_mono V.ι).1
      rw [Category.assoc, Category.assoc, Category.id_comp]
      have h3 : fromW ≫ pullback.fst (V.ι ≫ P.hom) t ≫ V.ι = W.ι ≫ pullback.fst P.hom t := by
        dsimp only [fromW]; rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
      change toW ≫ fromW ≫ pullback.fst (V.ι ≫ P.hom) t ≫ V.ι = pullback.fst (V.ι ≫ P.hom) t ≫ V.ι
      rw [h3, ← Category.assoc, Subcomplex.lift_ι]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, Category.id_comp]
      have h3 : fromW ≫ pullback.snd (V.ι ≫ P.hom) t = W.ι ≫ pullback.snd P.hom t :=
        pullback.lift_snd _ _ _
      change toW ≫ fromW ≫ pullback.snd (V.ι ≫ P.hom) t = pullback.snd (V.ι ≫ P.hom) t
      rw [h3, ← Category.assoc, Subcomplex.lift_ι]
      exact pullback.lift_snd _ _ _
  · apply (cancel_mono W.ι).1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      change fromW ≫ (toW ≫ W.ι) ≫ pullback.fst P.hom t = W.ι ≫ pullback.fst P.hom t
      rw [Subcomplex.lift_ι, pullback.lift_fst]
      dsimp only [fromW]
      rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
    · rw [Category.assoc, Category.assoc, Category.id_comp]
      change fromW ≫ (toW ≫ W.ι) ≫ pullback.snd P.hom t = W.ι ≫ pullback.snd P.hom t
      rw [Subcomplex.lift_ι, pullback.lift_snd]
      exact pullback.lift_snd _ _ _

/-- Restricting a `RightFibrationPointwiseEquivalence` to matching vertex subcomplexes yields a
`RightFibrationPointwiseEquivalence`. -/
private theorem rightFibrationPointwiseEquivalence_vertexSubcomplex_of_matching {S : SSet.{v}}
    {P Q : Over S} (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom)
    (f : P ⟶ Q) (hf : RightFibrationPointwiseEquivalence f)
    (PredP : P.left _⦋0⦌ → Prop) (PredQ : Q.left _⦋0⦌ → Prop)
    (hPredQ : ∀ (e : Q.left _⦋1⦌),
      Q.hom.app (op ⦋1⦌) e = Q.hom.app (op ⦋1⦌) (Q.left.σ 0 (Q.left.δ 1 e)) →
      (PredQ (Q.left.δ 1 e) ↔ PredQ (Q.left.δ 0 e)))
    (hMatch : ∀ x : P.left _⦋0⦌, PredP x ↔ PredQ (f.left.app (op ⦋0⦌) x)) :
    let P' : Over S := Over.mk ((vertexSubcomplex P.left PredP).ι ≫ P.hom)
    let Q' : Over S := Over.mk ((vertexSubcomplex Q.left PredQ).ι ≫ Q.hom)
    let f' : P' ⟶ Q' := Over.homMk
      (Subcomplex.lift ((vertexSubcomplex P.left PredP).ι ≫ f.left) (B := vertexSubcomplex Q.left PredQ) (by
        rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
        change PredQ (Q.left.map k.op (f.left.app (op d) σ.val))
        rw [← NatTrans.naturality_apply f.left k.op σ.val]
        exact (hMatch _).1 (σ.property k)))
      (by
        change Subcomplex.lift _ _ ≫ (vertexSubcomplex Q.left PredQ).ι ≫ Q.hom =
          (vertexSubcomplex P.left PredP).ι ≫ P.hom
        rw [← Category.assoc, Subcomplex.lift_ι, Category.assoc, Over.w f])
    RightFibrationPointwiseEquivalence f' := by
  intro P' Q' f' t
  let eP := vertexSubcomplexPullbackIso (P := P) PredP t
  let eQ := vertexSubcomplexPullbackIso (P := Q) PredQ t
  let fFib := ((Over.pullback t).map f).left
  let PredPt : (pullback P.hom t) _⦋0⦌ → Prop := fun x ↦ PredP ((pullback.fst P.hom t).app (op ⦋0⦌) x)
  let PredQt : (pullback Q.hom t) _⦋0⦌ → Prop := fun y ↦ PredQ ((pullback.fst Q.hom t).app (op ⦋0⦌) y)
  have hQ_edge : ∀ e : (pullback Q.hom t) _⦋1⦌,
      PredQt ((pullback Q.hom t).δ 1 e) ↔ PredQt ((pullback Q.hom t).δ 0 e) := by
    intro e
    let eQ' := (pullback.fst Q.hom t).app (op ⦋1⦌) e
    have hδ1 : (pullback.fst Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 1 e) = Q.left.δ 1 eQ' :=
      NatTrans.naturality_apply (pullback.fst Q.hom t) (SimplexCategory.δ (1 : Fin 2)).op e
    have hδ0 : (pullback.fst Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 0 e) = Q.left.δ 0 eQ' :=
      NatTrans.naturality_apply (pullback.fst Q.hom t) (SimplexCategory.δ (0 : Fin 2)).op e
    change PredQ ((pullback.fst Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 1 e)) ↔
      PredQ ((pullback.fst Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 0 e))
    rw [hδ1, hδ0]
    refine hPredQ eQ' ?_
    have hcond : (pullback.fst Q.hom t ≫ Q.hom) = pullback.snd Q.hom t ≫ t := pullback.condition
    have h1 : Q.hom.app (op ⦋1⦌) eQ' = t.app (op ⦋1⦌) ((pullback.snd Q.hom t).app (op ⦋1⦌) e) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcond (op ⦋1⦌)) e
    have h2 : Q.hom.app (op ⦋1⦌) (Q.left.σ 0 (Q.left.δ 1 eQ')) =
        S.σ 0 (Q.hom.app (op ⦋0⦌) (Q.left.δ 1 eQ')) :=
      NatTrans.naturality_apply Q.hom (SimplexCategory.σ (0 : Fin 1)).op (Q.left.δ 1 eQ')
    have h3 : Q.hom.app (op ⦋0⦌) (Q.left.δ 1 eQ') =
        t.app (op ⦋0⦌) ((pullback.snd Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 1 e)) := by
      rw [← hδ1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcond (op ⦋0⦌)) _
    have hΔ0 : (pullback.snd Q.hom t).app (op ⦋1⦌) e =
        (Δ[0] : SSet.{v}).σ 0 ((pullback.snd Q.hom t).app (op ⦋0⦌) ((pullback Q.hom t).δ 1 e)) := by
      apply stdSimplex.objEquiv.injective; ext i
      exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [h1, h2, h3, hΔ0]
    exact NatTrans.naturality_apply t (SimplexCategory.σ (0 : Fin 1)).op _
  have hMatch_t : ∀ x : (pullback P.hom t) _⦋0⦌, PredPt x ↔ PredQt (fFib.app (op ⦋0⦌) x) := by
    intro x
    change PredP ((pullback.fst P.hom t).app (op ⦋0⦌) x) ↔
      PredQ ((pullback.fst Q.hom t).app (op ⦋0⦌) (fFib.app (op ⦋0⦌) x))
    have hf_fst : fFib ≫ pullback.fst Q.hom t = pullback.fst P.hom t ≫ f.left := pullback.lift_fst _ _ _
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hf_fst (op ⦋0⦌)) x
    change (pullback.fst Q.hom t).app (op ⦋0⦌) (fFib.app (op ⦋0⦌) x) =
      f.left.app (op ⦋0⦌) ((pullback.fst P.hom t).app (op ⦋0⦌) x) at happ
    rw [happ]
    exact hMatch _
  have : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  have : (pullback P.hom t).KanComplex := kanComplex_pullback_of_rightFibrations _ hP _
  have : (pullback Q.hom t).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ _
  have hP_edge : ∀ e : (pullback P.hom t) _⦋1⦌,
      PredPt ((pullback P.hom t).δ 0 e) ↔ PredPt ((pullback P.hom t).δ 1 e) := by
    intro e
    have := (hQ_edge (fFib.app (op ⦋1⦌) e)).symm
    have hδ1 : (pullback Q.hom t).δ 1 (fFib.app (op ⦋1⦌) e) =
        fFib.app (op ⦋0⦌) ((pullback P.hom t).δ 1 e) :=
      (NatTrans.naturality_apply fFib (SimplexCategory.δ (1 : Fin 2)).op e).symm
    have hδ0 : (pullback Q.hom t).δ 0 (fFib.app (op ⦋1⦌) e) =
        fFib.app (op ⦋0⦌) ((pullback P.hom t).δ 0 e) :=
      (NatTrans.naturality_apply fFib (SimplexCategory.δ (0 : Fin 2)).op e).symm
    rw [hδ1, hδ0] at this
    exact (hMatch_t _).trans (this.trans (hMatch_t _).symm)
  have hSub := hasSimplicialHomotopyInverse_vertexSubcomplex_of_matching
    (K := pullback P.hom t) (L := pullback Q.hom t) (f := fFib) (P := PredPt) (Q := PredQt)
    (hf t) hP_edge (fun e ↦ (hQ_edge e).symm) hMatch_t
  have hSq : eP.inv ≫ ((Over.pullback t).map f').left ≫ eQ.hom =
      Subcomplex.lift ((vertexSubcomplex (pullback P.hom t) PredPt).ι ≫ fFib)
        (B := vertexSubcomplex (pullback Q.hom t) PredQt) (by
          rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
          change PredQt (((Over.pullback t).obj Q).left.map k.op (fFib.app (op d) σ.val))
          rw [← NatTrans.naturality_apply fFib k.op σ.val]
          exact (hMatch_t _).1 (σ.property k)) := by
    apply (cancel_mono (vertexSubcomplex (pullback Q.hom t) PredQt).ι).1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, Category.assoc]
      have h1 : eQ.hom ≫ (vertexSubcomplex (pullback Q.hom t) PredQt).ι ≫ pullback.fst Q.hom t =
          pullback.fst Q'.hom t ≫ (vertexSubcomplex Q.left PredQ).ι := by
        dsimp only [eQ, vertexSubcomplexPullbackIso]
        rw [← Category.assoc, Subcomplex.lift_ι]
        exact pullback.lift_fst _ _ _
      rw [h1]
      have hf'_fst : ((Over.pullback t).map f').left ≫ pullback.fst Q'.hom t =
          pullback.fst P'.hom t ≫ f'.left := pullback.lift_fst _ _ _
      have hf'_ι : f'.left ≫ (vertexSubcomplex Q.left PredQ).ι =
          (vertexSubcomplex P.left PredP).ι ≫ f.left := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
      rw [← Category.assoc ((Over.pullback t).map f').left, hf'_fst, Category.assoc, hf'_ι]
      have h2 : eP.inv ≫ pullback.fst P'.hom t ≫ (vertexSubcomplex P.left PredP).ι =
          (vertexSubcomplex (pullback P.hom t) PredPt).ι ≫ pullback.fst P.hom t := by
        dsimp only [eP, P', Over.mk_hom, vertexSubcomplexPullbackIso]
        rw [pullback.lift_fst_assoc]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
      rw [← Category.assoc, ← Category.assoc, Category.assoc eP.inv, h2, Category.assoc]
      have hf_fst : fFib ≫ pullback.fst Q.hom t = pullback.fst P.hom t ≫ f.left := pullback.lift_fst _ _ _
      rw [Category.assoc (vertexSubcomplex (pullback P.hom t) PredPt).ι fFib, hf_fst]
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, Category.assoc]
      have h1 : eQ.hom ≫ (vertexSubcomplex (pullback Q.hom t) PredQt).ι ≫ pullback.snd Q.hom t =
          pullback.snd Q'.hom t := by
        dsimp only [eQ, vertexSubcomplexPullbackIso]
        rw [← Category.assoc, Subcomplex.lift_ι]
        exact pullback.lift_snd _ _ _
      rw [h1]
      have hf'_snd : ((Over.pullback t).map f').left ≫ pullback.snd Q'.hom t =
          pullback.snd P'.hom t := pullback.lift_snd _ _ _
      rw [hf'_snd]
      have hf_snd : fFib ≫ pullback.snd Q.hom t = pullback.snd P.hom t := pullback.lift_snd _ _ _
      rw [Category.assoc, hf_snd]
      dsimp only [eP, vertexSubcomplexPullbackIso]
      exact pullback.lift_snd _ _ _
  have hKanSub : ∀ {K : SSet.{v}} {q : K ⟶ Δ[0]} (hq : rightFibrations q)
      (Pred : K _⦋0⦌ → Prop),
      (∀ e : K _⦋1⦌, Pred (K.δ 0 e) → Pred (K.δ 1 e)) →
      (vertexSubcomplex K Pred : SSet.{v}).KanComplex := by
    intro K q hq Pred hPred
    have hrf := rightFibrations_vertexSubcomplex_comp hq hPred
    have : (pullback ((vertexSubcomplex K Pred).ι ≫ q) (𝟙 Δ[0])).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ hrf (𝟙 Δ[0])
    exact kanComplex_of_iso (asIso (pullback.fst ((vertexSubcomplex K Pred).ι ≫ q) (𝟙 Δ[0])))
  have : (vertexSubcomplex (pullback P.hom t) PredPt : SSet.{v}).KanComplex :=
    hKanSub (rightFibrations.of_isPullback (IsPullback.of_hasPullback P.hom t) hP) PredPt
      (fun e he ↦ (hP_edge e).1 he)
  have : (vertexSubcomplex (pullback Q.hom t) PredQt : SSet.{v}).KanComplex :=
    hKanSub (rightFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom t) hQ) PredQt
      (fun e he ↦ (hQ_edge e).2 he)
  have : (pullback P'.hom t).KanComplex := kanComplex_of_iso eP.symm
  have : (pullback Q'.hom t).KanComplex := kanComplex_of_iso eQ.symm
  have : ((Over.pullback t).obj P').left.KanComplex := kanComplex_of_iso eP.symm
  have : ((Over.pullback t).obj Q').left.KanComplex := kanComplex_of_iso eQ.symm
  have : (pullback ((vertexSubcomplex P.left PredP).ι ≫ P.hom) t).KanComplex := kanComplex_of_iso eP.symm
  have : (pullback ((vertexSubcomplex Q.left PredQ).ι ≫ Q.hom) t).KanComplex := kanComplex_of_iso eQ.symm
  have h1 : HasSimplicialHomotopyInverse (eP.inv ≫ ((Over.pullback t).map f').left ≫ eQ.hom) := by
    rw [hSq]; exact hSub
  have h2 := hasSimplicialHomotopyInverse_of_comp_left_v
    (hasSimplicialHomotopyInverse_of_isIso eP.inv) h1
  exact hasSimplicialHomotopyInverse_of_comp_right_v
    (hasSimplicialHomotopyInverse_of_isIso eQ.hom) h2

/-- If two constant points `const x` and `const y` in a quasicategory `C` are homotopic, there is
an equivalence edge `e : Δ[1] ⟶ C` from `x` to `y`. -/
private theorem exists_equivalenceEdge_of_areHomotopic_const {C : SSet.{v}} [C.Quasicategory]
    {x y : C _⦋0⦌} (h : AreHomotopic (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C) (SSet.const y)) :
    ∃ e : (Δ[1] : SSet.{v}) ⟶ C,
      edgeVertex e 0 = x ∧ edgeVertex e 1 = y ∧
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  have := coherentIso_kanComplex.{v}
  obtain ⟨H, h0, h1⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 h
  let J : SSet.coherentIso.{v} ⟶ C := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H
  let e : (Δ[1] : SSet.{v}) ⟶ C := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ J
  have he : SSet.yonedaEquiv e = (SSet.coherentIso.hom.map J).edge := by
    dsimp only [e]
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  have hJ0 : J.app (op ⦋0⦌) SSet.coherentIso.x₀ = x := by
    have hcomp : SSet.const (X := (Δ[0] : SSet.{v})) SSet.coherentIso.x₀ ≫ J = SSet.const x := by
      dsimp only [J]
      rw [← Category.assoc,
        show SSet.const SSet.coherentIso.x₀ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (𝟙 Δ[0]) (SSet.const SSet.coherentIso.x₀) by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp,
        h0]
    have hy := congrArg SSet.yonedaEquiv hcomp
    simpa [SSet.yonedaEquiv_const] using hy
  have hJ1 : J.app (op ⦋0⦌) SSet.coherentIso.x₁ = y := by
    have hcomp : SSet.const (X := (Δ[0] : SSet.{v})) SSet.coherentIso.x₁ ≫ J = SSet.const y := by
      dsimp only [J]
      rw [← Category.assoc,
        show SSet.const SSet.coherentIso.x₁ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (𝟙 Δ[0]) (SSet.const SSet.coherentIso.x₁) by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp,
        h1]
    have hy := congrArg SSet.yonedaEquiv hcomp
    simpa [SSet.yonedaEquiv_const] using hy
  refine ⟨e, ?_, ?_, ?_⟩
  · have hEq : edgeVertex e 0 = C.δ 1 (SSet.yonedaEquiv e) := by
      have h1 := congrArg SSet.yonedaEquiv (edgeVertex_δ_one e)
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h1
      exact h1.symm
    rw [hEq, he, (SSet.coherentIso.hom.map J).src_eq, hJ0]
  · have hEq : edgeVertex e 1 = C.δ 0 (SSet.yonedaEquiv e) := by
      have h1 := congrArg SSet.yonedaEquiv (edgeVertex_δ_zero e)
      rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp] at h1
      exact h1.symm
    rw [hEq, he, (SSet.coherentIso.hom.map J).tgt_eq, hJ1]
  · exact ⟨(SSet.coherentIso.invStructHom.map J).ofEq he.symm⟩

private theorem categoricalEquivalences_op_catInfinityOpposite :
    SSet.categoricalEquivalences (SSet.opFunctor.map catInfinityOpposite.{u + 1}) := by
  have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have h := catInfinityOpposite_comp_catInfinityOpposite.{u + 1}.op
  rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id] at h
  have hIso := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h
  exact (categoricalEquivalences_iff_exists_inverse _).2
    ⟨SSet.opFunctor.map catInfinityOpposite.{u + 1}, hIso, hIso⟩

/-! ### Inverse-image predicate on edges of `Cat∞ᵒᵖ` -/

/-- Predicate on edges `g : Δ[1] ⟶ Cat∞ᵒᵖ` asserting that the associated right functor `g^*` of
the universal Cartesian fibration has opposite preserving `u`-small colimits and left exact. -/
private def isInverseImageOpEdge (g : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op) : Prop :=
  ∀ (gStar : pullback (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
      (edgeEndpointPoint g 1) ⟶
      pullback (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
      (edgeEndpointPoint g 0)),
    (IntervalCorrespondence.ofEdge (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom g).IsAssociatedRight gStar →
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map gStar) ∧
      IsLeftExact (SSet.opFunctor.map gStar)

private theorem opFunctorCompOpFunctorIso_inv_op_comp_slice (X : SSet.{v}) :
    SSet.opFunctorCompOpFunctorIso.inv.app X.op ≫
        SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.hom.app X) =
      𝟙 X.op := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl

private theorem classifiesLargeCartesianFibration_universal :
    ClassifiesLargeCartesianFibration
      (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
      (oppositeOfClassifier (SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1})) := by
  have hEqCl : oppositeOfClassifier (SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) =
      𝟙 catInfinity.{u + 1}.op ≫ catInfinity.oppositeIso.hom := by
    unfold oppositeOfClassifier
    rw [← Category.assoc, opFunctorCompOpFunctorIso_inv_op_comp_slice]
  have hCart : IsCartesianFibration (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 (cartesianClassifierPullback_rlp _)).1
  refine ⟨hCart, ?_⟩
  rw [hEqCl]
  let e : (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).left.obj ≅
      pullback ambientUniversalProjection.{u + 1}.hom (𝟙 catInfinity.{u + 1}.op ≫ catInfinity.oppositeIso.hom) :=
    ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
      (MarkedSSet.sharp.map (𝟙 catInfinity.{u + 1}.op ≫ catInfinity.oppositeIso.hom))).map
      MarkedSSet.forget).isoPullback
  exact .of_iso e (IsPullback.isoPullback_hom_snd _)

private theorem isInverseImageOpEdge_iff_functor
    (g : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    {C D : SmallQuasicategory.{u + 1}} {F : C.1 ⟶ D.1}
    (hF : opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
      catInfinityEdgeOf F) :
    isInverseImageOpEdge g ↔
      PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map F) ∧
        IsLeftExact (SSet.opFunctor.map F) := by
  have : C.1.Quasicategory := C.2
  have : D.1.Quasicategory := D.2
  have : C.1.op.Quasicategory := quasicategory_op
  have : D.1.op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 C.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).Quasicategory :=
    (quasicategory_ulift_iff _).2 D.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1).op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1).op.Quasicategory := quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C.1.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.op).Quasicategory :=
    (quasicategory_ulift_iff _).2 quasicategory_op
  let p := (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
  have hp : IsCartesianFibration p := classifiesLargeCartesianFibration_universal.{u}.1
  have : InnerFibration p := hp.innerFibration
  have : (pullback p (edgeEndpointPoint g 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  have : (pullback p (edgeEndpointPoint g 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd p _)
  have : (pullback p (edgeEndpointPoint g 0)).op.Quasicategory := quasicategory_op
  have : (pullback p (edgeEndpointPoint g 1)).op.Quasicategory := quasicategory_op
  have hEdgeCart : IsCartesianFibration (pullback.snd p g) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p g) hp
  have hEquivOf (gStar : pullback p (edgeEndpointPoint g 1) ⟶ pullback p (edgeEndpointPoint g 0))
      (hg : (IntervalCorrespondence.ofEdge p g).IsAssociatedRight gStar) :
      AreEquivalentFunctors (SSet.opFunctor.map gStar)
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map F)) := by
    have hEq1 := classifiesLargeCartesianFibration_universal.{u}.areEquivalentFunctors_edge g hg hF
    have hEq2 : AreEquivalentFunctors
        (SSet.opFunctor.map ((SSet.uliftFunctor.{u + 2, u + 1}).map F))
        ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.opFunctor.map F)) :=
      AreEquivalentFunctors.of_iso (uliftOpIso C.1) (uliftOpIso D.1)
        (by apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl)
    exact hEq1.op.trans hEq2
  constructor
  · intro hgAll
    obtain ⟨gStar, hg⟩ := (IntervalCorrespondence.ofEdge p g).exists_isAssociatedRight hEdgeCart
    have ⟨hCol, hLex⟩ := hgAll gStar hg
    have hEq := hEquivOf gStar hg
    exact ⟨(preservesSmallColimits_ulift_iff.{u, u + 1} _).1 (hEq.preservesSmallColimits_iff.1 hCol),
      (isLeftExact_ulift_iff _).1 (hEq.isLeftExact_iff.1 hLex)⟩
  · rintro ⟨hCol, hLex⟩ gStar hg
    have hEq := hEquivOf gStar hg
    exact ⟨hEq.preservesSmallColimits_iff.2 ((preservesSmallColimits_ulift_iff.{u, u + 1} _).2 hCol),
      hEq.isLeftExact_iff.2 ((isLeftExact_ulift_iff _).2 hLex)⟩

private theorem catInfinityEdgeOf_source_local {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    stdSimplex.δ (1 : Fin 2) ≫ catInfinityEdgeOf F = SSet.const (catInfinity.vertexEquiv.symm C) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ((catInfinity.edgeEquiv C D).symm F).property.1

private theorem catInfinityEdgeOf_target_local {C D : SmallQuasicategory.{u + 1}} (F : C.1 ⟶ D.1) :
    stdSimplex.δ (0 : Fin 2) ≫ catInfinityEdgeOf F = SSet.const (catInfinity.vertexEquiv.symm D) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  apply catInfinity.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ((catInfinity.edgeEquiv C D).symm F).property.2

/-- Converting an edge `g : Δ[1] ⟶ C.op` to its reversed edge in `C`. -/
private theorem opEdgeMap_comp_opOpIso_δ {C : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ C.op) (i : Fin 2) :
    stdSimplex.δ i ≫ opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app C =
      SSet.const (SSet.opObjEquiv (edgeVertex g i)) := by
  have h1 : stdSimplex.δ i ≫ opEdgeMap g =
      SSet.const (SSet.opObjEquiv.symm (edgeVertex g i)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp]
    have hop : (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map g = opEdgeMap g := rfl
    rw [← hop, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    have hδ : stdSimplex.δ i ≫ (stdSimplex.opIso ⦋1⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) := by
      apply SSet.yonedaEquiv.injective
      apply (SSet.opObjEquiv (X := (Δ[1] : SSet.{v}))).injective
      apply stdSimplex.objEquiv.injective
      ext t; fin_cases i <;> fin_cases t <;> rfl
    rw [hδ, Category.assoc, ← SSet.opFunctor.map_comp]
    have hEdgeV : stdSimplex.δ i.rev ≫ g = SSet.const (edgeVertex g i) := by
      fin_cases i
      · exact edgeVertex_δ_one g
      · exact edgeVertex_δ_zero g
    rw [hEdgeV]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    have hC := opFunctor_map_const_vertex (edgeVertex g i)
    rw [← Iso.inv_comp_eq] at hC
    exact hC.symm.trans (SSet.yonedaEquiv_symm_zero _).symm
  rw [← Category.assoc, h1, SSet.const_comp]
  rfl

private theorem yonedaEquiv_opEdgeMap_comp_opOpIso {C : SSet.{v}} (g : (Δ[1] : SSet.{v}) ⟶ C.op) :
    SSet.yonedaEquiv (opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app C) =
      SSet.opObjEquiv (SSet.yonedaEquiv g) := by
  change (g.app (op ⦋1⦌) ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)))) =
    g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  congr 1; apply stdSimplex.objEquiv.injective; ext j; fin_cases j <;> rfl

private theorem yonedaEquiv_const_one {X : SSet.{v}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv (SSet.const v : (Δ[1] : SSet.{v}) ⟶ X) = (Edge.id v).edge :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ X.map φ.op v) (by ext j; fin_cases j <;> rfl)

private theorem isIso_homMk_edgeMk'_id {C : SSet.{v}} [C.Quasicategory] (y : C _⦋0⦌) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (Edge.id y).edge)) := by
  have hAux : ∀ {a b : C _⦋0⦌} (ha : a = y) (hb : b = y) (e : C.Edge a b),
      e.edge = (Edge.id y).edge → IsIso (HomotopyCategory.homMk e) := by
    intro a b ha hb e he
    cases ha; cases hb
    have : e = Edge.id y := Edge.ext he
    rw [this, HomotopyCategory.homMk_id]; infer_instance
  exact hAux (Edge.id y).src_eq (Edge.id y).tgt_eq _ rfl

private theorem isInverseImageOpEdge_iff_of_twoSimplex
    {σ : (Δ[2] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op}
    (he : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))))) :
    isInverseImageOpEdge (stdSimplex.δ (2 : Fin 3) ≫ σ) ↔
      isInverseImageOpEdge (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
  have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  let σOp : (Δ[2] : SSet.{u + 2}) ⟶ catInfinity.{u + 1} :=
    (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫ SSet.opFunctorCompOpFunctorIso.hom.app _
  have hFace (i : Fin 3) :
      stdSimplex.δ i ≫ σOp =
        opEdgeMap (stdSimplex.δ i.rev ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ := by
    dsimp only [σOp, opEdgeMap]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    rw [SSet.opFunctor.map_comp]
    have hIso : stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) := by
      apply SSet.yonedaEquiv.injective
      apply (SSet.opObjEquiv (X := (Δ[2] : SSet.{u + 2}))).injective
      apply stdSimplex.objEquiv.injective
      ext t; fin_cases i <;> fin_cases t <;> rfl
    rw [← Category.assoc, hIso, Category.assoc]
  obtain ⟨C₀, C₁, f, hf⟩ : ∃ (C₀ C₁ : SmallQuasicategory.{u + 1}) (f : C₀.1 ⟶ C₁.1),
      stdSimplex.δ (2 : Fin 3) ≫ σOp = catInfinityEdgeOf f :=
    ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  obtain ⟨C₂, g, hg⟩ : ∃ (C₂ : SmallQuasicategory.{u + 1}) (g : C₁.1 ⟶ C₂.1),
      stdSimplex.δ (0 : Fin 3) ≫ σOp = catInfinityEdgeOf g := by
    have hSrc : catInfinity.vertexEquiv
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σOp)) = C₁ := by
      have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0) =
          stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2)
        congr 1; ext j; fin_cases j; rfl
      rw [← Category.assoc, hSimp, Category.assoc, hf,
        catInfinityEdgeOf_target_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    obtain ⟨g, hg⟩ := exists_eq_catInfinityEdgeOf (stdSimplex.δ (0 : Fin 3) ≫ σOp) hSrc rfl
    exact ⟨_, g, hg⟩
  obtain ⟨h, hh⟩ : ∃ (h : C₀.1 ⟶ C₂.1), stdSimplex.δ (1 : Fin 3) ≫ σOp = catInfinityEdgeOf h := by
    have hSrc : catInfinity.vertexEquiv
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σOp)) = C₀ := by
      have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1) =
          stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)
        congr 1; ext j; fin_cases j; rfl
      rw [← Category.assoc, hSimp, Category.assoc, hf,
        catInfinityEdgeOf_source_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    have hTgt : catInfinity.vertexEquiv
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σOp)) = C₂ := by
      have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
          stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
        change stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1) =
          stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0)
        congr 1
      rw [← Category.assoc, hSimp, Category.assoc, hg,
        catInfinityEdgeOf_target_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    exact exists_eq_catInfinityEdgeOf (stdSimplex.δ (1 : Fin 3) ≫ σOp) hSrc hTgt
  have : C₀.1.Quasicategory := C₀.2
  have : C₁.1.Quasicategory := C₁.2
  have : C₂.1.Quasicategory := C₂.2
  have : C₀.1.op.Quasicategory := quasicategory_op
  have : C₁.1.op.Quasicategory := quasicategory_op
  have : C₂.1.op.Quasicategory := quasicategory_op
  have hHom : AreHomotopic h (f ≫ g) := catInfinity_twoSimplex_areHomotopic σOp hf hg hh
  have hfIso : SSet.categoricalEquivalences f := by
    rw [← isIso_homMk_catInfinity_iff_categoricalEquivalences f]
    have hEqEdge : catInfinityEdgeOf f =
        opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ :=
      hf.symm.trans (hFace 2)
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct _).1 he
    have hOpIso : IsIso (HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (X := catInfinity.{u + 1})
          (opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1})))) := by
      apply (isIso_homMk_iff_nonempty_invStruct _).2
      rw [yonedaEquiv_opEdgeMap_comp_opOpIso]
      have hδ1op {X : SSet.{u + 2}} (u : X.op _⦋1⦌) (i : Fin 2) :
          X.δ i (SSet.opObjEquiv u) = SSet.opObjEquiv (X.op.δ i.rev u) := by
        exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ ↦ X.map φ.op u)
          (by ext j; fin_cases i <;> fin_cases j <;> rfl)
      have hδ2op {X : SSet.{u + 2}} (u : X.op _⦋2⦌) (i : Fin 3) :
          X.δ i (SSet.opObjEquiv u) = SSet.opObjEquiv (X.op.δ i.rev u) := by
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋2⦌ ↦ X.map φ.op u)
          (by ext j; fin_cases i <;> fin_cases j <;> rfl)
      let eOrig := Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))
      let eOp : catInfinity.{u + 1}.Edge
          (SSet.opObjEquiv (catInfinity.{u + 1}.op.δ 0 eOrig.edge))
          (SSet.opObjEquiv (catInfinity.{u + 1}.op.δ 1 eOrig.edge)) :=
        Edge.mk (SSet.opObjEquiv eOrig.edge) (hδ1op eOrig.edge 1) (hδ1op eOrig.edge 0)
      let gOp : catInfinity.{u + 1}.Edge
          (SSet.opObjEquiv (catInfinity.{u + 1}.op.δ 1 eOrig.edge))
          (SSet.opObjEquiv (catInfinity.{u + 1}.op.δ 0 eOrig.edge)) :=
        Edge.mk (SSet.opObjEquiv I.inv.edge)
          ((hδ1op I.inv.edge 1).trans (congrArg SSet.opObjEquiv I.inv.tgt_eq))
          ((hδ1op I.inv.edge 0).trans (congrArg SSet.opObjEquiv I.inv.src_eq))
      have hIdOp (z : catInfinity.{u + 1}.op _⦋0⦌) :
          SSet.opObjEquiv (Edge.id z).edge = (Edge.id (SSet.opObjEquiv z)).edge :=
        congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ catInfinity.{u + 1}.map φ.op z)
          (by ext j; fin_cases j <;> rfl)
      let invOp : eOp.InvStruct :=
        { inv := gOp
          homInvId := Edge.CompStruct.mk (SSet.opObjEquiv I.invHomId.simplex)
            ((hδ2op _ 2).trans (congrArg SSet.opObjEquiv I.invHomId.d₀))
            ((hδ2op _ 0).trans (congrArg SSet.opObjEquiv I.invHomId.d₂))
            ((hδ2op _ 1).trans ((congrArg SSet.opObjEquiv I.invHomId.d₁).trans (hIdOp _)))
          invHomId := Edge.CompStruct.mk (SSet.opObjEquiv I.homInvId.simplex)
            ((hδ2op _ 2).trans (congrArg SSet.opObjEquiv I.homInvId.d₀))
            ((hδ2op _ 0).trans (congrArg SSet.opObjEquiv I.homInvId.d₂))
            ((hδ2op _ 1).trans ((congrArg SSet.opObjEquiv I.homInvId.d₁).trans (hIdOp _))) }
      exact ⟨invOp.ofEq rfl⟩
    change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf f))))
    rwa [hEqEdge]
  have hOpG : AreEquivalentFunctors (SSet.opFunctor.map g) (SSet.opFunctor.map h) := by
    have h1 : AreEquivalentFunctors (SSet.opFunctor.map h)
        (SSet.opFunctor.map f ≫ SSet.opFunctor.map g) := by
      rw [← SSet.opFunctor.map_comp]
      exact AreEquivalentFunctors.of_areHomotopic hHom.op
    have h2 : AreEquivalentFunctors (SSet.opFunctor.map f ≫ SSet.opFunctor.map g)
        (SSet.opFunctor.map g) :=
      ⟨SSet.opFunctor.map f, 𝟙 _, (SSet.categoricalEquivalences_op_iff f).2 hfIso,
        SSet.categoricalEquivalences.id_mem _, by rw [Category.comp_id]; exact .refl _⟩
    exact (h1.trans h2).symm
  have h2eq : opEdgeMap (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
      catInfinityEdgeOf g := (hFace 0).symm.trans hg
  have h1eq : opEdgeMap (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
      catInfinityEdgeOf h := (hFace 1).symm.trans hh
  rw [isInverseImageOpEdge_iff_functor _ h2eq, isInverseImageOpEdge_iff_functor _ h1eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hOpG.preservesSmallColimits_iff.1 h1, hOpG.isLeftExact_iff.1 h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hOpG.preservesSmallColimits_iff.2 h1, hOpG.isLeftExact_iff.2 h2⟩⟩

private theorem isInverseImageOpEdge_iff_of_homMk_eq
    {x y : catInfinity.{u + 1}.op _⦋0⦌}
    (e₁ e₂ : catInfinity.{u + 1}.op.Edge x y)
    (h : HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂) :
    isInverseImageOpEdge (SSet.yonedaEquiv.symm e₁.edge) ↔
      isInverseImageOpEdge (SSet.yonedaEquiv.symm e₂.edge) := by
  have : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have maps (p : catInfinity.{u + 1}.op.Edge x y) :
      (edgeClassComparison catInfinity.{u + 1}.op).map (HomotopyCategory.homMk p) =
        Truncated.HomotopyCategory₂.homMk p.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun h ↦ h.homotopyCategory₂_fac)
      p.toTruncated
  obtain ⟨t⟩ := Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    ((maps e₁).symm.trans ((congrArg (edgeClassComparison catInfinity.{u + 1}.op).map h).trans (maps e₂)))
  let cs : Edge.CompStruct e₁ (.id y) e₂ := Edge.CompStruct.ofTruncated t
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op := SSet.yonedaEquiv.symm cs.simplex
  have hδ (i : Fin 3) : stdSimplex.δ i ≫ σ =
      SSet.yonedaEquiv.symm (catInfinity.{u + 1}.op.δ i cs.simplex) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge := by rw [hδ 2, cs.d₂]
  have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₂.edge := by rw [hδ 1, cs.d₁]
  have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id y).edge := by
    rw [hδ 0, cs.d₀]
  have he : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)))) := by
    rw [h0, Equiv.apply_symm_apply]
    exact isIso_homMk_edgeMk'_id y
  rw [← h2, ← h1]
  exact isInverseImageOpEdge_iff_of_twoSimplex he

private theorem isInverseImageOpEdge_op_catInfinityOpposite_iff
    (e : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    (h0 : SSet.opObjEquiv (edgeVertex e 0) ∈ LTop.{u}.obj (op ⦋0⦌))
    (h1 : SSet.opObjEquiv (edgeVertex e 1) ∈ LTop.{u}.obj (op ⦋0⦌)) :
    isInverseImageOpEdge (e ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1}) ↔
      SSet.yonedaEquiv (opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) ∈
        LTop.{u}.obj (op ⦋1⦌) := by
  let eL : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1} :=
    opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}
  obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
      eL = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hOpComm : opEdgeMap (e ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1}) ≫
      SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
      eL ≫ catInfinityOpposite.{u + 1} := by
    dsimp only [eL, opEdgeMap]
    rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
    have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality catInfinityOpposite.{u + 1}
    change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map e ≫
        (SSet.opFunctor ⋙ SSet.opFunctor).map catInfinityOpposite.{u + 1} ≫
        SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} = _
    rw [hNat]; simp only [Category.assoc]; rfl
  obtain ⟨C', D', F', hF'⟩ : ∃ (C' D' : SmallQuasicategory.{u + 1}) (F' : C'.1 ⟶ D'.1),
      opEdgeMap (e ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1}) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
      catInfinityEdgeOf F' := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  have hF'op : AreEquivalentFunctors F' (SSet.opFunctor.map F) := by
    apply AreEquivalentFunctors.of_opposite
    rw [← hF, ← hOpComm]
    exact hF'
  have : C.1.Quasicategory := C.2
  have : D.1.Quasicategory := D.2
  have : C'.1.Quasicategory := C'.2
  have : D'.1.Quasicategory := D'.2
  have : C'.1.op.Quasicategory := quasicategory_op
  have : D'.1.op.Quasicategory := quasicategory_op
  have : C.1.op.Quasicategory := quasicategory_op
  have : D.1.op.Quasicategory := quasicategory_op
  have : C.1.op.op.Quasicategory := quasicategory_op
  have : D.1.op.op.Quasicategory := quasicategory_op
  have hEqF : AreEquivalentFunctors (SSet.opFunctor.map F') F :=
    hF'op.op.trans (AreEquivalentFunctors.of_iso
      (SSet.opFunctorCompOpFunctorIso.app C.1) (SSet.opFunctorCompOpFunctorIso.app D.1)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality F))
  have hC : IsInfinityTopos.{u, u + 1} C.1 := by
    have hSrc : stdSimplex.δ (1 : Fin 2) ≫ eL = SSet.const (catInfinity.vertexEquiv.symm C) := by
      rw [hF]; exact catInfinityEdgeOf_source_local F
    have hSrc' := opEdgeMap_comp_opOpIso_δ e 1
    have hEqV : catInfinity.vertexEquiv.symm C = SSet.opObjEquiv (edgeVertex e 1) := by
      have := congrArg SSet.yonedaEquiv (hSrc.symm.trans hSrc')
      simpa [SSet.yonedaEquiv_const] using this
    rw [mem_LTop_vertex_iff, ← hEqV, Equiv.apply_symm_apply] at h1
    exact h1
  have hD : IsInfinityTopos.{u, u + 1} D.1 := by
    have hTgt : stdSimplex.δ (0 : Fin 2) ≫ eL = SSet.const (catInfinity.vertexEquiv.symm D) := by
      rw [hF]; exact catInfinityEdgeOf_target_local F
    have hTgt' := opEdgeMap_comp_opOpIso_δ e 0
    have hEqV : catInfinity.vertexEquiv.symm D = SSet.opObjEquiv (edgeVertex e 0) := by
      have := congrArg SSet.yonedaEquiv (hTgt.symm.trans hTgt')
      simpa [SSet.yonedaEquiv_const] using this
    rw [mem_LTop_vertex_iff, ← hEqV, Equiv.apply_symm_apply] at h0
    exact h0
  rw [isInverseImageOpEdge_iff_functor _ hF', show opEdgeMap e ≫ SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
    catInfinityEdgeOf F from hF, mem_LTop_catInfinityEdgeOf_iff]
  constructor
  · rintro ⟨hCol', hLex'⟩
    have hCol : PresheafAmbient.PreservesSmallColimits.{u} F := hEqF.preservesSmallColimits_iff.1 hCol'
    have hLex : IsLeftExact F := hEqF.isLeftExact_iff.1 hLex'
    exact ⟨hC, hD, hCol, (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).1 hLex⟩
  · rintro ⟨_, _, hCol, hFin⟩
    have hLex : IsLeftExact F :=
      (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).2 hFin
    exact ⟨hEqF.preservesSmallColimits_iff.2 hCol, hEqF.isLeftExact_iff.2 hLex⟩

/-! ### Base-change comparison of `classifierCoefficientPullbackMap` to `lTopMarkedFibration` -/

/-- Canonical pullback-composition isomorphism identifying the pullback of `cartesianClassifierPullback (𝟙 B)`
along `q : S ⟶ B` with `cartesianClassifierPullback q`. -/
private def cartesianClassifierPullbackBaseChangeIso {S : SSet.{v + 1}}
    (q : S ⟶ catInfinity.{v}.op) :
    (Over.pullback (MarkedSSet.sharp.map q)).obj (cartesianClassifierPullback (𝟙 catInfinity.{v}.op)) ≅
      cartesianClassifierPullback q := by
  let Z := ambientMarkedUniversalProjection.{v}
  have h1 : MarkedSSet.sharp.map q ≫ MarkedSSet.sharp.map (𝟙 catInfinity.{v}.op ≫ catInfinity.oppositeIso.hom) =
      MarkedSSet.sharp.map (q ≫ catInfinity.oppositeIso.hom) := by
    rw [← MarkedSSet.sharp.map_comp, Category.id_comp]
  let e1 : pullback (pullback.snd Z.hom (MarkedSSet.sharp.map (𝟙 catInfinity.{v}.op ≫ catInfinity.oppositeIso.hom)))
      (MarkedSSet.sharp.map q) ≅ pullback Z.hom (MarkedSSet.sharp.map (q ≫ catInfinity.oppositeIso.hom)) :=
    pullbackLeftPullbackSndIso Z.hom (MarkedSSet.sharp.map (𝟙 catInfinity.{v}.op ≫ catInfinity.oppositeIso.hom))
      (MarkedSSet.sharp.map q) ≪≫
    pullback.congrHom (rfl : Z.hom = Z.hom) h1
  refine Over.isoMk e1 ?_
  change e1.hom ≫ pullback.snd _ _ = pullback.snd _ _
  dsimp only [e1, Iso.trans_hom]
  rw [Category.assoc, pullback.congrHom_hom, pullback.lift_snd, Category.comp_id]
  exact pullbackLeftPullbackSndIso_hom_snd _ _ _

/-- Canonical pullback-composition isomorphism identifying `classifierCoefficientOver q C` with
`(Over.pullback q).obj (classifierCoefficientOver (𝟙 B) C)`. -/
private def classifierCoefficientOverBaseChangeIso {S : SSet.{v + 1}}
    (q : S ⟶ catInfinity.{v}.op) (C : SmallQuasicategory.{v}) :
    classifierCoefficientOver q C ≅
      (Over.pullback q).obj (classifierCoefficientOver (𝟙 catInfinity.{v}.op) C) := by
  let π := simplicialOvercategoryProjection
    (SSet.const (categoricalClassifierVertex C) : (Δ[0] : SSet.{v + 1}) ⟶ catInfinity.{v}.op)
  let e : pullback π q ≅ pullback (pullback.snd π (𝟙 catInfinity.{v}.op)) q :=
    (pullback.congrHom rfl (Category.comp_id q)).symm ≪≫
      (pullbackLeftPullbackSndIso π (𝟙 catInfinity.{v}.op) q).symm
  refine Over.isoMk e ?_
  change e.hom ≫ pullback.snd _ _ = pullback.snd _ _
  dsimp only [e, Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc,
    show (pullbackLeftPullbackSndIso π (𝟙 catInfinity.{v}.op) q).inv ≫
        pullback.snd (pullback.snd π (𝟙 catInfinity.{v}.op)) q = pullback.snd π (q ≫ 𝟙 catInfinity.{v}.op) by
      rw [Iso.inv_comp_eq]; exact (pullbackLeftPullbackSndIso_hom_snd _ _ _).symm,
    pullback.congrHom_inv, pullback.lift_snd, Category.comp_id]

/-- The base-changed universal coefficient comparison over `S = LTopᵒᵖ` for `C = Xᵒᵖ`. -/
private def lTopCoeffComparison (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :
    let C : SmallQuasicategory.{u + 1} := ⟨X.op, @quasicategory_op _ hX.quasicategory⟩
    classifierCoefficientOver lTopOppositeClassifier.{u} C ⟶
      Over.mk (MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
        lTopMarkedFibration.{u}) := by
  intro C
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let K := catInfinity.lift C
  exact (classifierCoefficientOverBaseChangeIso q C).hom ≫
    (Over.pullback q).map (classifierCoefficientPullbackMap (𝟙 B) C) ≫
    (coefficientProjectionBaseChangeIso K (cartesianClassifierPullback (𝟙 B)) q).hom ≫
    coefficientProjectionPost K (cartesianClassifierPullbackBaseChangeIso q).hom

private theorem rightFibrationPointwiseEquivalence_lTopCoeffComparison
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :
    RightFibrationPointwiseEquivalence (lTopCoeffComparison X hX) := by
  let C : SmallQuasicategory.{u + 1} := ⟨X.op, @quasicategory_op _ hX.quasicategory⟩
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let K := catInfinity.lift C
  have : B.Quasicategory := quasicategory_op
  have h1 : rightFibrations (classifierCoefficientOver (𝟙 B) C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have h2 : rightFibrations (MarkedSSet.coefficientProjection K (cartesianClassifierPullback (𝟙 B))) :=
    MarkedSSet.rightFibrations_coefficientProjection K _ (cartesianClassifierPullback_rlp (𝟙 B))
  have hP1 : rightFibrations (classifierCoefficientOver q C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hP2 : rightFibrations ((Over.pullback q).obj (classifierCoefficientOver (𝟙 B) C)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) h1
  have hP3 : rightFibrations ((Over.pullback q).obj
      (Over.mk (MarkedSSet.coefficientProjection K (cartesianClassifierPullback (𝟙 B))))).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) h2
  have hrlp4 : MarkedSSet.markedAnodyne.rlp
      ((Over.pullback (MarkedSSet.sharp.map q)).obj (cartesianClassifierPullback (𝟙 B))).hom :=
    MarkedSSet.markedAnodyne.rlp.of_isPullback (IsPullback.of_hasPullback _ _)
      (cartesianClassifierPullback_rlp (𝟙 B))
  have hP4 : rightFibrations (MarkedSSet.coefficientProjection K
      ((Over.pullback (MarkedSSet.sharp.map q)).obj (cartesianClassifierPullback (𝟙 B)))) :=
    MarkedSSet.rightFibrations_coefficientProjection K _ hrlp4
  have hP5 : rightFibrations (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}) :=
    MarkedSSet.rightFibrations_coefficientProjection K _ rlp_lTopMarkedFibration.{u}
  exact rightFibrationPointwiseEquivalence_comp hP1 hP2 hP5
    (rightFibrationPointwiseEquivalence_of_iso (classifierCoefficientOverBaseChangeIso q C))
    (rightFibrationPointwiseEquivalence_comp hP2 hP3 hP5
      (rightFibrationPointwiseEquivalence_baseChange q h1 h2
        (rightFibrationPointwiseEquivalence_classifierCoefficientPullbackMap (𝟙 B) C))
      (rightFibrationPointwiseEquivalence_comp hP3 hP4 hP5
        (rightFibrationPointwiseEquivalence_of_iso
          (coefficientProjectionBaseChangeIso K (cartesianClassifierPullback (𝟙 B)) q))
        (rightFibrationPointwiseEquivalence_coefficientProjectionPost_of_iso K hrlp4
          rlp_lTopMarkedFibration.{u} (cartesianClassifierPullbackBaseChangeIso q))))

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `coefficientVertexFunctor` with base change and post-isomorphism along
`q : T ⟶ S`. -/
private theorem coefficientVertexFunctor_baseChange_post {S T K : SSet.{v}}
    (b : T ⟶ S) {Z : MarkedSSetOver S} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    {Z' : MarkedSSetOver T} (hZ' : MarkedSSet.markedAnodyne.rlp Z'.hom)
    (eZ : (Over.pullback (MarkedSSet.sharp.map b)).obj Z ≅ Z')
    (x : (pullback (MarkedSSet.coefficientProjection K Z) b) _⦋0⦌) :
    let fMap := (coefficientProjectionBaseChangeIso K Z b).hom ≫ coefficientProjectionPost K eZ.hom
    let x' := fMap.left.app (op ⦋0⦌) x
    let x₀ := (pullback.fst (MarkedSSet.coefficientProjection K Z) b).app (op ⦋0⦌) x
    let t := SSet.const (X := (Δ[0] : SSet.{v})) ((MarkedSSet.coefficientProjection K Z').app (op ⦋0⦌) x')
    let s := SSet.const (X := (Δ[0] : SSet.{v})) ((MarkedSSet.coefficientProjection K Z).app (op ⦋0⦌) x₀)
    ∃ fibIso : pullback Z'.hom.hom t ≅ pullback Z.hom.hom s,
      coefficientVertexFunctor hZ' x' ≫ fibIso.hom = coefficientVertexFunctor hZ x₀ := by
  intro fMap x' x₀ t s
  have hts : t ≫ b = s := by
    have hw : fMap.left ≫ MarkedSSet.coefficientProjection K Z' =
        pullback.snd (MarkedSSet.coefficientProjection K Z) b := Over.w fMap
    have h1 : (MarkedSSet.coefficientProjection K Z').app (op ⦋0⦌) x' =
        (pullback.snd (MarkedSSet.coefficientProjection K Z) b).app (op ⦋0⦌) x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hw (op ⦋0⦌)) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := MarkedSSet.coefficientProjection K Z) (g := b)) (op ⦋0⦌)) x
    change (MarkedSSet.coefficientProjection K Z).app (op ⦋0⦌) x₀ =
      b.app (op ⦋0⦌) ((pullback.snd (MarkedSSet.coefficientProjection K Z) b).app (op ⦋0⦌) x) at h2
    rw [SSet.const_comp, h1]; exact congrArg SSet.const h2.symm
  let fHom : pullback Z'.hom.hom t ⟶ pullback Z.hom.hom s :=
    pullback.lift
      (pullback.fst Z'.hom.hom t ≫ eZ.inv.left.hom ≫
        (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom)
      (pullback.snd Z'.hom.hom t)
      (by
        have h1 : eZ.inv.left.hom ≫
            ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom.hom = Z'.hom.hom :=
          congrArg MarkedSSet.Hom.hom (Over.w eZ.inv)
        have h2 : (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom ≫ Z.hom.hom =
            ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom.hom ≫ b :=
          congrArg MarkedSSet.Hom.hom (pullback.condition (f := Z.hom) (g := MarkedSSet.sharp.map b))
        rw [Category.assoc, Category.assoc, h2, ← Category.assoc eZ.inv.left.hom, h1,
          pullback.condition_assoc, hts])
  let fInv : pullback Z.hom.hom s ⟶ pullback Z'.hom.hom t :=
    pullback.lift
      (((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).lift
        (pullback.fst Z.hom.hom s) (pullback.snd Z.hom.hom s ≫ t)
        (by
          change pullback.fst Z.hom.hom s ≫ Z.hom.hom = (pullback.snd Z.hom.hom s ≫ t) ≫ b
          rw [pullback.condition, Category.assoc, hts]) ≫ eZ.hom.left.hom)
      (pullback.snd Z.hom.hom s)
      (by
        have h1 : eZ.hom.left.hom ≫ Z'.hom.hom =
            ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom.hom :=
          congrArg MarkedSSet.Hom.hom (Over.w eZ.hom)
        rw [Category.assoc, h1]
        exact ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
          MarkedSSet.forget).lift_snd _ _ _)
  let fibIso : pullback Z'.hom.hom t ≅ pullback Z.hom.hom s :=
    { hom := fHom
      inv := fInv
      hom_inv_id := by
        apply pullback.hom_ext
        · have : IsIso eZ.inv.left.hom :=
            inferInstanceAs (IsIso (MarkedSSet.forget.map ((Over.forget _).mapIso eZ).inv))
          apply (cancel_mono eZ.inv.left.hom).1
          have hInvId : eZ.hom.left.hom ≫ eZ.inv.left.hom = 𝟙 _ := by
            rw [← MarkedSSet.comp_hom, ← Over.comp_left, eZ.hom_inv_id, Over.id_left, MarkedSSet.id_hom]
          rw [Category.assoc, Category.assoc, Category.id_comp]
          have hL1 : fInv ≫ pullback.fst Z'.hom.hom t =
              ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).lift
                (pullback.fst Z.hom.hom s) (pullback.snd Z.hom.hom s ≫ t)
                (by change pullback.fst Z.hom.hom s ≫ Z.hom.hom = (pullback.snd Z.hom.hom s ≫ t) ≫ b
                    rw [pullback.condition, Category.assoc, hts]) ≫ eZ.hom.left.hom :=
            pullback.lift_fst _ _ _
          rw [← Category.assoc fInv, hL1, Category.assoc, hInvId]
          have hIdR : ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).lift
              (pullback.fst Z.hom.hom s) (pullback.snd Z.hom.hom s ≫ t)
              (by change pullback.fst Z.hom.hom s ≫ Z.hom.hom = (pullback.snd Z.hom.hom s ≫ t) ≫ b
                  rw [pullback.condition, Category.assoc, hts]) ≫
              𝟙 ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).left.obj =
              ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).lift
                (pullback.fst Z.hom.hom s) (pullback.snd Z.hom.hom s ≫ t)
                (by change pullback.fst Z.hom.hom s ≫ Z.hom.hom = (pullback.snd Z.hom.hom s ≫ t) ≫ b
                    rw [pullback.condition, Category.assoc, hts]) := Category.comp_id _
          rw [hIdR]
          apply ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
            MarkedSSet.forget).hom_ext
          · rw [Category.assoc,
              ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
                MarkedSSet.forget).lift_fst]
            exact pullback.lift_fst _ _ _
          · rw [Category.assoc,
              ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
                MarkedSSet.forget).lift_snd]
            have hSnd : fHom ≫ pullback.snd Z.hom.hom s = pullback.snd Z'.hom.hom t :=
              pullback.lift_snd _ _ _
            rw [← Category.assoc fHom, hSnd]
            have h1 : eZ.inv.left.hom ≫
                MarkedSSet.forget.map (pullback.snd Z.hom (MarkedSSet.sharp.map b)) = Z'.hom.hom :=
              congrArg MarkedSSet.Hom.hom (Over.w eZ.inv)
            rw [Category.assoc, h1, ← pullback.condition]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · have hInvId : eZ.hom.left.hom ≫ eZ.inv.left.hom = 𝟙 _ := by
            rw [← MarkedSSet.comp_hom, ← Over.comp_left, eZ.hom_inv_id, Over.id_left, MarkedSSet.id_hom]
          rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            ← Category.assoc eZ.hom.left.hom, hInvId, Category.id_comp, Category.id_comp]
          exact ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map
            MarkedSSet.forget).lift_fst _ _ _
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, Category.id_comp] }
  refine ⟨fibIso, ?_⟩
  have hMonoFst : Mono (pullback.fst Z.hom.hom s) := by
    have hm : Mono s := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact (IsPullback.of_hasPullback Z.hom.hom s).mono_fst_of_mono hm
  apply (cancel_mono (pullback.fst Z.hom.hom s)).1
  apply (functionSpaceVertexEquiv K Z.left.obj).injective
  apply SSet.yonedaEquiv.symm.injective
  have hPost1 (g : K ⟶ pullback Z.hom.hom s) :
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z.left.obj (g ≫ pullback.fst Z.hom.hom s)) =
        SSet.const (functionSpaceVertexEquiv K (pullback Z.hom.hom s) g) ≫
          (ihom K).map (pullback.fst Z.hom.hom s) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    exact (functionSpaceVertexEquiv_post _ _).symm
  have hVertComp {A : SSet.{v}} {W : MarkedSSetOver A} (hW : MarkedSSet.markedAnodyne.rlp W.hom)
      (z : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K W).left : SSet.{v}) _⦋0⦌) :
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K W.left.obj
          (coefficientVertexFunctor hW z ≫
            pullback.fst W.hom.hom (SSet.const ((MarkedSSet.coefficientProjection K W).app (op ⦋0⦌) z)))) =
        SSet.const z ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map W.hom)
            (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj A)))).hom ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) W.left).ι := by
    let sw : (Δ[0] : SSet.{v}) ⟶ A := SSet.const ((MarkedSSet.coefficientProjection K W).app (op ⦋0⦌) z)
    let zw : (pullback (MarkedSSet.coefficientProjection K W) sw) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const z) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]))
    have hFun : SSet.const (X := (Δ[0] : SSet.{v}))
          (functionSpaceVertexEquiv K (pullback W.hom.hom sw) (coefficientVertexFunctor hW z)) =
        SSet.const zw ≫ (coefficientFiberCoreIso K W hW sw).hom ≫
          (equivalenceCore ((ihom K).obj (pullback W.hom.hom sw))).ι := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact functionSpaceVertexEquiv_coefficientVertexFunctor hW z
    have h1 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K W.left.obj
          (coefficientVertexFunctor hW z ≫ pullback.fst W.hom.hom sw)) =
        SSet.const (functionSpaceVertexEquiv K (pullback W.hom.hom sw) (coefficientVertexFunctor hW z)) ≫
          (ihom K).map (pullback.fst W.hom.hom sw) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact (functionSpaceVertexEquiv_post _ _).symm
    rw [h1, hFun, Category.assoc, Category.assoc, coefficientFiberCoreIso_hom_comp_fst K W hW sw]
    have hzf : SSet.const (X := (Δ[0] : SSet.{v})) zw ≫
        pullback.fst (MarkedSSet.coefficientProjection K W) sw = SSet.const z := by
      have : SSet.const (X := (Δ[0] : SSet.{v})) zw =
          pullback.lift (SSet.const z) (𝟙 Δ[0]) (by rw [SSet.const_comp, Category.id_comp]) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      rw [this, pullback.lift_fst]
    rw [← Category.assoc (SSet.const zw), hzf]
  have hRHS := hVertComp hZ x₀
  rw [hRHS]
  have hFstEq : fibIso.hom ≫ pullback.fst Z.hom.hom s =
      pullback.fst Z'.hom.hom t ≫ eZ.inv.left.hom ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, hFstEq, ← Category.assoc (coefficientVertexFunctor hZ' x')]
  have hPost2 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z.left.obj
        ((coefficientVertexFunctor hZ' x' ≫ pullback.fst Z'.hom.hom t) ≫
          eZ.inv.left.hom ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom)) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv K Z'.left.obj
          (coefficientVertexFunctor hZ' x' ≫ pullback.fst Z'.hom.hom t)) ≫
        (ihom K).map (eZ.inv.left.hom ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (functionSpaceVertexEquiv_post _ _).symm
  rw [hPost2, hVertComp hZ' x']
  have hSubNat {M₁ M₂ : MarkedSSet.{v}} (g : M₁ ⟶ M₂) :
      (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) M₁).ι ≫ (ihom K).map g.hom =
        ((ihom (MarkedSSet.flat.obj K)).map g).hom ≫
          (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) M₂).ι := by
    apply MonoidalClosed.uncurry_injective
    have hEv (M : MarkedSSet.{v}) :
        MonoidalClosed.uncurry (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) M).ι =
          ((ihom.ev (MarkedSSet.flat.obj K)).app M).hom := by
      change _ = MarkedSSet.tensorHomUnderlying (MarkedSSet.uncurryHom (𝟙 _))
      rw [MarkedSSet.tensorHomUnderlying_uncurryHom, MarkedSSet.id_hom, Category.id_comp]
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_left, hEv, hEv]
    have hNat : ((ihom.ev (MarkedSSet.flat.obj K)).app M₁) ≫ g =
        (MarkedSSet.flat.obj K ◁ (ihom (MarkedSSet.flat.obj K)).map g) ≫
          ((ihom.ev (MarkedSSet.flat.obj K)).app M₂) :=
      ((ihom.ev (MarkedSSet.flat.obj K)).naturality g).symm
    exact congrArg MarkedSSet.Hom.hom hNat
  have hSubFst : (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K)
        ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).left).ι ≫
        (ihom K).map (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom =
      ((ihom (MarkedSSet.flat.obj K)).map (pullback.fst Z.hom (MarkedSSet.sharp.map b))).hom ≫
        (MarkedSSet.ihomSubcomplex (MarkedSSet.flat.obj K) Z.left).ι :=
    hSubNat (pullback.fst Z.hom (MarkedSSet.sharp.map b))
  rw [Category.assoc, Category.assoc, Category.assoc,
    CategoryTheory.Functor.map_comp, ← Category.assoc (MarkedSSet.ihomSubcomplex _ _).ι,
    hSubNat eZ.inv.left, Category.assoc, hSubFst]
  have hx' : SSet.const (X := (Δ[0] : SSet.{v})) x' = SSet.const x ≫ fMap.left :=
    (SSet.const_comp x fMap.left).symm
  have hx₀ : SSet.const (X := (Δ[0] : SSet.{v})) x₀ =
      SSet.const x ≫ pullback.fst (MarkedSSet.coefficientProjection K Z) b :=
    (SSet.const_comp x (pullback.fst (MarkedSSet.coefficientProjection K Z) b)).symm
  rw [hx', hx₀]
  dsimp only [fMap]
  rw [Over.comp_left, Category.assoc, Category.assoc]
  have hPostFst {W : SSet.{v}}
      (g : ((ihom (MarkedSSet.flat.obj K)).obj Z'.left).obj ⟶ W) :
      (coefficientProjectionPost K eZ.hom).left ≫ (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z'.hom)
            (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj T)))).hom ≫ g =
        (MarkedSSet.markedCore _).ι ≫
          (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map
            ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom)
            (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj T)))).hom ≫
          ((ihom (MarkedSSet.flat.obj K)).map eZ.hom.left).hom ≫ g := by
    rw [← Category.assoc (MarkedSSet.markedCore _).ι,
      ← Category.assoc (coefficientProjectionPost K eZ.hom).left,
      coefficientProjectionPost_left_ι_fst K eZ.hom, Category.assoc, Category.assoc]
  change SSet.const x ≫ (coefficientProjectionBaseChangeIso K Z b).hom.left ≫
      (coefficientProjectionPost K eZ.hom).left ≫ (MarkedSSet.markedCore _).ι ≫
      (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map Z'.hom)
        (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj T)))).hom ≫ _ = _
  rw [hPostFst]
  have hInvId : ((ihom (MarkedSSet.flat.obj K)).map eZ.hom.left).hom ≫
      ((ihom (MarkedSSet.flat.obj K)).map eZ.inv.left).hom = 𝟙 _ := by
    rw [← MarkedSSet.comp_hom, ← CategoryTheory.Functor.map_comp, ← Over.comp_left,
      eZ.hom_inv_id, Over.id_left, CategoryTheory.Functor.map_id, MarkedSSet.id_hom]
  rw [← Category.assoc ((ihom (MarkedSSet.flat.obj K)).map eZ.hom.left).hom,
    hInvId, Category.id_comp]
  have hBC := coefficientProjectionBaseChangeIso_hom_fst K Z b
  change SSet.const x ≫ ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso K Z b)).hom ≫
      (MarkedSSet.markedCore _).ι ≫
      (pullback.fst ((ihom (MarkedSSet.flat.obj K)).map
        ((Over.pullback (MarkedSSet.sharp.map b)).obj Z).hom)
        (curry (snd (MarkedSSet.flat.obj K) (MarkedSSet.sharp.obj T)))).hom ≫
      ((ihom (MarkedSSet.flat.obj K)).map (pullback.fst Z.hom (MarkedSSet.sharp.map b))).hom ≫ _ = _
  rw [← Category.assoc _ ((ihom (MarkedSSet.flat.obj K)).map (pullback.fst Z.hom (MarkedSSet.sharp.map b))).hom,
    ← Category.assoc (MarkedSSet.markedCore _).ι,
    ← Category.assoc ((Over.forget _).mapIso (coefficientProjectionBaseChangeIso K Z b)).hom,
    hBC, Category.assoc, Category.assoc, Category.assoc]

private theorem isIso_homMk_δ2_iff_δ1_of_twoSimplex {C : SSet.{u}} [C.Quasicategory] (σ₂ : C _⦋2⦌)
    (hd₀ : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 0 σ₂)))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 2 σ₂))) ↔
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 1 σ₂))) := by
  let e₀₁ : SSet.Edge (C.δ 1 (C.δ 2 σ₂)) (C.δ 0 (C.δ 2 σ₂)) := SSet.Edge.mk' (C.δ 2 σ₂)
  have h01 : C.δ 1 (C.δ 0 σ₂) = C.δ 0 (C.δ 2 σ₂) :=
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 0) (j := 1) (by decide)) σ₂).symm
  have h10 : C.δ 1 (C.δ 1 σ₂) = C.δ 1 (C.δ 2 σ₂) :=
    (ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 1) (j := 1) (by decide)) σ₂).symm
  have h00 : C.δ 0 (C.δ 1 σ₂) = C.δ 0 (C.δ 0 σ₂) :=
    ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_δ (X := C) (n := 0) (i := 0) (j := 0) (by decide)) σ₂
  let e₁₂ : SSet.Edge (C.δ 0 (C.δ 2 σ₂)) (C.δ 0 (C.δ 0 σ₂)) :=
    (SSet.Edge.mk' (C.δ 0 σ₂)).ofEq h01 rfl
  let e₀₂ : SSet.Edge (C.δ 1 (C.δ 2 σ₂)) (C.δ 0 (C.δ 0 σ₂)) :=
    (SSet.Edge.mk' (C.δ 1 σ₂)).ofEq h10 h00
  have he₁₂_iso : IsIso (SSet.HomotopyCategory.homMk e₁₂) :=
    (LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk e₁₂).mp
      ((LeanFormalizations.Quasicategories.edge_mem_equivalenceCore_iff_isIso_homMk
        (SSet.Edge.mk' (C.δ 0 σ₂))).mpr hd₀)
  let t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂ :=
    SSet.Edge.CompStruct.ofTruncated
      { simplex := σ₂
        d₂ := rfl
        d₀ := rfl
        d₁ := rfl }
  have h₂ : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (C.δ 2 σ₂))) ↔
      IsIso (SSet.HomotopyCategory.homMk e₀₂) := by
    change IsIso (SSet.HomotopyCategory.homMk e₀₁) ↔ _
    rw [← SSet.HomotopyCategory.homMk_comp_homMk t]
    constructor
    · intro h
      let : IsIso (SSet.HomotopyCategory.homMk e₀₁) := h
      infer_instance
    · intro h
      let : IsIso (SSet.HomotopyCategory.homMk e₀₁ ≫ SSet.HomotopyCategory.homMk e₁₂) := h
      exact IsIso.of_isIso_comp_right (SSet.HomotopyCategory.homMk e₀₁) (SSet.HomotopyCategory.homMk e₁₂)
  exact h₂.trans ⟨isIso_homMk_of_edge_eq e₀₂ _ rfl, isIso_homMk_of_edge_eq _ e₀₂ rfl⟩

private theorem isIso_dualFace_iff_of_twoSimplex {C : SSet.{u}} [C.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (h : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ))))) :
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ σ)))) ↔
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)))) := by
  rw [stdSimplex.yonedaEquiv_δ_comp] at h
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp]
  exact isIso_homMk_δ2_iff_δ1_of_twoSimplex _ h

private theorem categoricalEquivalences_of_equivalentFunctors
    {A B A' B' : SSet.{v}} [A.Quasicategory] [B.Quasicategory] [A'.Quasicategory] [B'.Quasicategory]
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : AreEquivalentFunctors f f') (hf' : categoricalEquivalences f') :
    categoricalEquivalences f := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact categoricalEquivalences.of_postcomp f b hb
    (categoricalEquivalences_of_areHomotopic hab.symm (categoricalEquivalences.comp_mem a f' ha hf'))

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_associatedRight_universal_of_isIso
    (g : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    (hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g)))) :
    let p := (cartesianClassifierPullback (𝟙 catInfinity.{u + 1}.op)).hom.hom
    ∀ {gStar : pullback p (edgeEndpointPoint g 1) ⟶ pullback p (edgeEndpointPoint g 0)},
      (IntervalCorrespondence.ofEdge p g).IsAssociatedRight gStar → categoricalEquivalences gStar := by
  intro p gStar hG
  let C := catInfinity.{u + 1}
  let i : C.op.op ⟶ C := SSet.opFunctorCompOpFunctorIso.hom.app C
  let g' := opEdgeMap g ≫ i
  have : C.op.Quasicategory := quasicategory_op
  have : C.op.op.Quasicategory := quasicategory_op
  obtain ⟨A, B, F, hF⟩ : ∃ (A B : SmallQuasicategory.{u + 1}) (F : A.1 ⟶ B.1),
      g' = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
  let e := Edge.mk' (SSet.yonedaEquiv (opEdgeMap g))
  have he : IsIso (HomotopyCategory.homMk e) := isIso_homMk_opEdgeMap_of_isIso g hIso
  have heMap : IsIso (HomotopyCategory.homMk (e.map i)) :=
    (isIso_homMk_iff_nonempty_invStruct _).2
      (((isIso_homMk_iff_nonempty_invStruct _).1 he).map fun I ↦ I.map i)
  have hg' : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g'))) := by
    apply isIso_homMk_of_edge_eq (e.map i) _ _ heMap
    change i.app (op ⦋1⦌) (SSet.yonedaEquiv (opEdgeMap g)) = SSet.yonedaEquiv (opEdgeMap g ≫ i)
    rw [SSet.yonedaEquiv_comp]
  have hFI : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf F)))) := by
    rw [← hF]
    exact hg'
  have hFCat := (isIso_homMk_catInfinity_iff_categoricalEquivalences F).1 hFI
  have hEq := classifiesLargeCartesianFibration_universal.{u}.areEquivalentFunctors_edge g hG hF
  have : InnerFibration p := classifiesLargeCartesianFibration_universal.{u}.1.innerFibration
  have : (pullback p (edgeEndpointPoint g 0)).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  have : (pullback p (edgeEndpointPoint g 1)).Quasicategory := quasicategory_of_innerFibration (pullback.snd p _)
  have : A.1.Quasicategory := A.2
  have : B.1.Quasicategory := B.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj A.1).Quasicategory := (quasicategory_ulift_iff _).2 A.2
  have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj B.1).Quasicategory := (quasicategory_ulift_iff _).2 B.2
  exact categoricalEquivalences_of_equivalentFunctors hEq (categoricalEquivalences_uliftFunctor_map hFCat)

/-- Matching of the inverse-image predicate and transport of equivalences across the coefficient comparison. -/
private theorem lTopCoeffComparison_vertex_matching
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (h : (classifierCoefficientOver lTopOppositeClassifier.{u}
      ⟨X.op, @quasicategory_op _ hX.quasicategory⟩).left _⦋0⦌) :
    let C : SmallQuasicategory.{u + 1} := ⟨X.op, @quasicategory_op _ hX.quasicategory⟩
    let w := categoricalClassifierVertex C
    let h₁ := (pullback.fst (simplicialOvercategoryProjection (SSet.const w :
        (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) lTopOppositeClassifier.{u}).app (op ⦋0⦌) h
    (isInverseImageCoeffVertex X ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h) ↔
      isInverseImageOpEdge (overVertexEdge w h₁)) ∧
    (IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge w h₁)))) →
      categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
        ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h))) := by
  intro C w h₁
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let K := catInfinity.lift C
  let Z₀ := cartesianClassifierPullback (𝟙 B)
  have h₀ : MarkedSSet.markedAnodyne.rlp Z₀.hom := cartesianClassifierPullback_rlp (𝟙 B)
  have : B.Quasicategory := quasicategory_op
  have : X.Quasicategory := hX.quasicategory
  have : K.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : K.op.Quasicategory := quasicategory_op
  let m_univ := classifierCoefficientPullbackMap (𝟙 B) C
  let x : (pullback (MarkedSSet.coefficientProjection K Z₀) q) _⦋0⦌ :=
    (((classifierCoefficientOverBaseChangeIso q C).hom ≫
      (Over.pullback q).map m_univ).left).app (op ⦋0⦌) h
  let x₀ : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}) _⦋0⦌ :=
    (pullback.fst (MarkedSSet.coefficientProjection K Z₀) q).app (op ⦋0⦌) x
  obtain ⟨fibBC, hBC⟩ := coefficientVertexFunctor_baseChange_post (K := K) q h₀ rlp_lTopMarkedFibration.{u}
    (cartesianClassifierPullbackBaseChangeIso q) x
  -- Step 1: reduce `lTopCoeffComparison` vertex to `m_univ` vertex `x₀ = m_univ h_univ`
  let h_univ : (classifierCoefficientOver (𝟙 B) C).left _⦋0⦌ :=
    ((classifierCoefficientOverBaseChangeIso q C).hom.left ≫
      pullback.fst (classifierCoefficientOver (𝟙 B) C).hom q).app (op ⦋0⦌) h
  have hx₀_eq : x₀ = m_univ.left.app (op ⦋0⦌) h_univ := by
    have hf : ((classifierCoefficientOverBaseChangeIso q C).hom ≫
        (Over.pullback q).map m_univ).left ≫ pullback.fst (MarkedSSet.coefficientProjection K Z₀) q =
        ((classifierCoefficientOverBaseChangeIso q C).hom.left ≫
          pullback.fst (classifierCoefficientOver (𝟙 B) C).hom q) ≫ m_univ.left := by
      rw [Over.comp_left, Category.assoc, Category.assoc]
      exact congrArg ((classifierCoefficientOverBaseChangeIso q C).hom.left ≫ ·)
        (pullback.lift_fst _ _ _)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) h
  have h1st : (pullback.fst (simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B))
      (𝟙 B)).app (op ⦋0⦌) h_univ = h₁ := by
    let πw := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
    have hf : (classifierCoefficientOverBaseChangeIso q C).hom.left ≫
        pullback.fst (pullback.snd πw (𝟙 B)) q ≫ pullback.fst πw (𝟙 B) =
        pullback.fst πw q := by
      have hInvFst : (pullbackLeftPullbackSndIso πw (𝟙 B) q).inv ≫
          pullback.fst (pullback.snd πw (𝟙 B)) q ≫ pullback.fst πw (𝟙 B) =
          pullback.fst πw (q ≫ 𝟙 B) := by
        rw [Iso.inv_comp_eq]; exact (pullbackLeftPullbackSndIso_hom_fst πw (𝟙 B) q).symm
      change ((pullback.congrHom rfl (Category.comp_id q)).symm ≪≫
          (pullbackLeftPullbackSndIso πw (𝟙 B) q).symm).hom ≫
          pullback.fst (pullback.snd πw (𝟙 B)) q ≫ pullback.fst πw (𝟙 B) = pullback.fst πw q
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, hInvFst, pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) h
  -- Step 2: connect `h_univ` to the final vertex `universalClassifierIdVertex C`
  have hCart0 : IsCartesianFibration Z₀.hom.hom := classifiesLargeCartesianFibration_universal.{u}.1
  have : InnerFibration Z₀.hom.hom := hCart0.innerFibration
  have hQ0 (t : (Δ[0] : SSet.{u + 2}) ⟶ B) : (pullback Z₀.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z₀.hom.hom t)
  have hCartL : IsCartesianFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hCartL.innerFibration
  have hQL (t : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op) :
      (pullback lTopMarkedFibration.{u}.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom t)
  have hFin := isFinal_universalClassifierIdVertex C
  have hR_univ : rightFibrations (classifierCoefficientOver (𝟙 B) C).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have : InnerFibration (classifierCoefficientOver (𝟙 B) C).hom :=
    ((isRightFibration_iff_rightFibrations _).2 hR_univ).innerFibration
  have : (classifierCoefficientOver (𝟙 B) C).left.Quasicategory :=
    quasicategory_of_innerFibration (classifierCoefficientOver (𝟙 B) C).hom
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : (rightMappingSpace h_univ (universalClassifierIdVertex C)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
  obtain ⟨eU⟩ : Nonempty ((classifierCoefficientOver (𝟙 B) C).left.Edge h_univ (universalClassifierIdVertex C)) := by
    have htk' : trivialKanFibrations (terminal.from (rightMappingSpace h_univ (universalClassifierIdVertex C))) :=
      (trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace _).1
        ((isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFin) h_univ
    obtain ⟨sSec, -⟩ := (trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 htk'
    exact ⟨rightMappingSpaceEdgeEquiv h_univ (universalClassifierIdVertex C)
      (sSec.app (op ⦋0⦌) ((terminal.from (Δ[0] : SSet.{u + 2})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))⟩
  -- Push `eU` to `MarkedSSet.coefficientProjection K Z₀`
  let eCoeff : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}) _⦋1⦌ :=
    m_univ.left.app (op ⦋1⦌) eU.edge
  let g_e : (Δ[1] : SSet.{u + 2}) ⟶ B :=
    SSet.yonedaEquiv.symm eCoeff ≫ MarkedSSet.coefficientProjection K Z₀
  have hge_eq : g_e = SSet.yonedaEquiv.symm eU.edge ≫ (classifierCoefficientOver (𝟙 B) C).hom := by
    dsimp only [g_e, eCoeff]
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
    exact congrArg (SSet.yonedaEquiv.symm eU.edge ≫ ·) (Over.w m_univ)
  have heCoeff1 : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}).δ 1 eCoeff = x₀ := by
    rw [hx₀_eq]
    exact (NatTrans.naturality_apply m_univ.left (SimplexCategory.δ (1 : Fin 2)).op eU.edge).symm.trans
      (congrArg (m_univ.left.app (op ⦋0⦌)) eU.src_eq)
  have heCoeff0 : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}).δ 0 eCoeff =
      m_univ.left.app (op ⦋0⦌) (universalClassifierIdVertex C) :=
    (NatTrans.naturality_apply m_univ.left (SimplexCategory.δ (0 : Fin 2)).op eU.edge).symm.trans
      (congrArg (m_univ.left.app (op ⦋0⦌)) eU.tgt_eq)
  -- Step 3: show `homMk (edgeOfMap g_e) = homMk (overVertexEdgeStruct w h₁)` via the 2-simplex of `eU` in `B_{/w}`
  let eSlice : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B) :=
    SSet.yonedaEquiv.symm eU.edge ≫ pullback.fst (simplicialOvercategoryProjection (SSet.const w)) (𝟙 B)
  let σSlice : (Δ[2] : SSet.{u + 2}) ⟶ B :=
    (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const w) Δ[1] eSlice).val
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σSlice = g_e := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    dsimp only [σSlice]
    rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv (SSet.const w) eSlice,
      hge_eq]
    dsimp only [eSlice]
    rw [Category.assoc]
    have hcond : pullback.fst (simplicialOvercategoryProjection (SSet.const w)) (𝟙 B) ≫
        simplicialOvercategoryProjection (SSet.const w) =
        (classifierCoefficientOver (𝟙 B) C).hom ≫ 𝟙 B := pullback.condition
    rw [hcond, Category.comp_id]
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σSlice = overVertexEdge w h₁ := by
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ eSlice = SSet.const h₁ := by
      dsimp only [eSlice]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, eU.src_eq,
        SSet.yonedaEquiv_symm_zero, SSet.const_comp, h1st]
    dsimp only [σSlice, overVertexEdge]
    rw [← SSet.yonedaEquiv_symm_zero h₁] at hδ1
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ1,
      simplicialOvercategoryHomEquiv_naturality (SSet.const w) (stdSimplex.δ (1 : Fin 2)) eSlice,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialJoinStdIso 1 0).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σSlice = SSet.yonedaEquiv.symm (Edge.id w).edge := by
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ eSlice = SSet.const (overcategoryVertex (Edge.id w)) := by
      dsimp only [eSlice]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, eU.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
      exact universalClassifierIdVertex_fst C
    have hIdVal : (simplicialOvercategoryHomEquiv (SSet.const w) Δ[0]
        (SSet.const (overcategoryVertex (Edge.id w)))).val =
        (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm (Edge.id w).edge := by
      rw [← SSet.yonedaEquiv_symm_zero (overcategoryVertex (Edge.id w)),
        ← simplicialOvercategoryVertexEquiv_apply_val]
      exact simplicialOvercategoryVertexEquiv_overcategoryVertex (Edge.id w)
    have hEq1 : (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const w) Δ[0] (stdSimplex.δ (0 : Fin 2) ≫ eSlice)).val =
        SSet.yonedaEquiv.symm (Edge.id w).edge := by
      rw [hδ0, hIdVal, Iso.inv_hom_id_assoc]
    rw [← hEq1, simplicialOvercategoryHomEquiv_naturality (SSet.const w) (stdSimplex.δ (0 : Fin 2)) eSlice,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialJoinStdIso 1 0).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  have hge_iff_h1 : isInverseImageOpEdge g_e ↔ isInverseImageOpEdge (overVertexEdge w h₁) := by
    rw [← hσ2, ← hσ1]
    refine isInverseImageOpEdge_iff_of_twoSimplex ?_
    rw [hσ0, Equiv.apply_symm_apply]
    exact isIso_homMk_edgeMk'_id w
  -- Step 4: apply `areHomotopic_of_coefficientEdge` and `isCategoricalEquivalence_universalClassifierCoeff_id`
  have hEdgeCart : IsCartesianFibration (pullback.snd Z₀.hom.hom g_e) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z₀.hom.hom g_e) hCart0
  have := hQ0 (edgeEndpointPoint g_e 0)
  have := hQ0 (edgeEndpointPoint g_e 1)
  have := hQ0 (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌) x₀))
  have := hQ0 (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌)
    (m_univ.left.app (op ⦋0⦌) (universalClassifierIdVertex C))))
  have := hQL (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}).app (op ⦋0⦌)
    ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h)))
  have : (pullback Z₀.hom.hom (edgeEndpointPoint g_e 0)).op.Quasicategory := quasicategory_op
  have : (pullback Z₀.hom.hom (edgeEndpointPoint g_e 1)).op.Quasicategory := quasicategory_op
  have : (pullback Z₀.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌) x₀))).op.Quasicategory :=
    quasicategory_op
  have : (pullback Z₀.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K Z₀).app (op ⦋0⦌)
    (m_univ.left.app (op ⦋0⦌) (universalClassifierIdVertex C))))).op.Quasicategory := quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom
    (SSet.const (X := (Δ[0] : SSet.{u + 2})) ((MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}).app (op ⦋0⦌)
      ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h)))).op.Quasicategory := quasicategory_op
  obtain ⟨gStar, hgStar⟩ := (IntervalCorrespondence.ofEdge Z₀.hom.hom g_e).exists_isAssociatedRight hEdgeCart
  have hHom := areHomotopic_of_coefficientEdge h₀ eCoeff hgStar
  have hCatId : SSet.categoricalEquivalences
      (coefficientVertexFunctor h₀ (m_univ.left.app (op ⦋0⦌) (universalClassifierIdVertex C))) :=
    isCategoricalEquivalence_universalClassifierCoeff_id C
  have hEqOp : AreEquivalentFunctors
      (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
        ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h)))
      (SSet.opFunctor.map gStar) := by
    have hEqBC : AreEquivalentFunctors
        (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
          ((lTopCoeffComparison X hX).left.app (op ⦋0⦌) h))
        (coefficientVertexFunctor h₀ x₀) := by
      refine AreEquivalentFunctors.of_iso (Iso.refl _) fibBC ?_
      rw [Iso.refl_hom, Category.id_comp]
      exact hBC
    let e0 := eqToIso (congrArg (fun t ↦ pullback Z₀.hom.hom t)
      (edgeEndpointPoint_eq_const_δ (MarkedSSet.coefficientProjection K Z₀) eCoeff 0))
    let e1 := eqToIso (congrArg (fun t ↦ pullback Z₀.hom.hom t)
      (edgeEndpointPoint_eq_const_δ (MarkedSSet.coefficientProjection K Z₀) eCoeff 1))
    have hEqSrc : AreEquivalentFunctors (coefficientVertexFunctor h₀ x₀)
        (coefficientVertexFunctor h₀ ((MarkedSSet.markedCore _).toSSet.δ 1 eCoeff) ≫ e1.hom) := by
      have hTr : ∀ (v₁ v₂ : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}) _⦋0⦌)
          (hv : v₁ = v₂),
          AreEquivalentFunctors (coefficientVertexFunctor h₀ v₂) (coefficientVertexFunctor h₀ v₁) := by
        rintro _ _ rfl; exact .refl _
      exact (hTr _ _ heCoeff1).trans (AreEquivalentFunctors.of_iso (Iso.refl _) e1 (by simp))
    have hEqId : SSet.categoricalEquivalences
        (coefficientVertexFunctor h₀ ((MarkedSSet.markedCore _).toSSet.δ 0 eCoeff) ≫ e0.hom) := by
      have hTr : ∀ (v₁ v₂ : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K Z₀).left : SSet.{u + 2}) _⦋0⦌)
          (hv : v₁ = v₂),
          SSet.categoricalEquivalences (coefficientVertexFunctor h₀ v₂) →
          SSet.categoricalEquivalences (coefficientVertexFunctor h₀ v₁) := by
        rintro _ _ rfl h; exact h
      exact SSet.categoricalEquivalences.comp_mem _ _ (hTr _ _ heCoeff0 hCatId)
        (SSet.categoricalEquivalences.of_isIso e0.hom)
    have hEqG : AreEquivalentFunctors
        (coefficientVertexFunctor h₀ ((MarkedSSet.markedCore _).toSSet.δ 0 eCoeff) ≫ e0.hom ≫ gStar)
        gStar :=
      ⟨coefficientVertexFunctor h₀ ((MarkedSSet.markedCore _).toSSet.δ 0 eCoeff) ≫ e0.hom, 𝟙 _,
        hEqId, SSet.categoricalEquivalences.id_mem _, by rw [Category.comp_id, Category.assoc]; exact .refl _⟩
    exact (hEqBC.trans (hEqSrc.trans ((AreEquivalentFunctors.of_areHomotopic hHom).trans hEqG))).op
  have hge_iff_gStar : isInverseImageOpEdge g_e ↔
      PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map gStar) ∧
        IsLeftExact (SSet.opFunctor.map gStar) := by
    constructor
    · intro hAll; exact hAll gStar hgStar
    · rintro ⟨hCol, hLex⟩ gStar' hgStar'
      have hHomG := (IntervalCorrespondence.ofEdge Z₀.hom.hom g_e).areHomotopic_of_isAssociatedRight
        hEdgeCart hgStar' hgStar
      have hEqG' := (AreEquivalentFunctors.of_areHomotopic hHomG).op
      exact ⟨hEqG'.preservesSmallColimits_iff.2 hCol, hEqG'.isLeftExact_iff.2 hLex⟩
  constructor
  · rw [← hge_iff_h1, hge_iff_gStar]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hEqOp.preservesSmallColimits_iff.1 h1, hEqOp.isLeftExact_iff.1 h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨hEqOp.preservesSmallColimits_iff.2 h1, hEqOp.isLeftExact_iff.2 h2⟩⟩
  · intro hIso
    have hgIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv g_e))) := by
      rw [← hσ2]
      apply (isIso_dualFace_iff_of_twoSimplex σSlice ?_).2
      · rw [hσ1]
        exact hIso
      · rw [hσ0, Equiv.apply_symm_apply]
        exact isIso_homMk_edgeMk'_id w
    have hCatG : categoricalEquivalences gStar :=
      categoricalEquivalences_associatedRight_universal_of_isIso g_e hgIso hgStar
    exact (categoricalEquivalences_op_iff _).1
      (categoricalEquivalences_of_equivalentFunctors hEqOp ((categoricalEquivalences_op_iff _).2 hCatG))

/-! ### Assembling the `RightFibrationZigzag` over `LTopᵒᵖ` -/

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- A fiberwise edge in `q^*(B_{/y})` has homotopic source and target edges in `B`. -/
private theorem property_overVertexEdge_pullback_overcategory_fiber_edge
    (Pred : ((Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op) → Prop)
    (hPred : ∀ {x y : catInfinity.{u + 1}.op _⦋0⦌} (e₁ e₂ : catInfinity.{u + 1}.op.Edge x y),
      HomotopyCategory.homMk e₁ = HomotopyCategory.homMk e₂ →
      (Pred (SSet.yonedaEquiv.symm e₁.edge) ↔ Pred (SSet.yonedaEquiv.symm e₂.edge)))
    {S : SSet.{u + 2}} (q : S ⟶ catInfinity.{u + 1}.op) (y : catInfinity.{u + 1}.op _⦋0⦌)
    (e : (pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) q) _⦋1⦌)
    (hDeg : (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌) e =
      (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌)
        ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).σ 0
          ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).δ 1 e))) :
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    Pred (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌)
        ((pullback π q).δ 1 e))) ↔
      Pred (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌)
        ((pullback π q).δ 0 e))) := by
  intro π
  let B := catInfinity.{u + 1}.op
  let e1 : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B) :=
    SSet.yonedaEquiv.symm e ≫ pullback.fst π q
  let σ : (Δ[2] : SSet.{u + 2}) ⟶ B :=
    (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] e1).val
  have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm (B.σ 0 (B.δ 1 (SSet.yonedaEquiv (e1 ≫ π)))) := by
    have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
      change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
      congr 1; ext j; fin_cases j <;> rfl
    dsimp only [σ]
    rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv (SSet.const y) e1]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have hProj : e1 ≫ π = SSet.yonedaEquiv.symm e ≫ pullback.snd π q ≫ q := by
      dsimp only [e1]; rw [Category.assoc, pullback.condition]
    have hApp : SSet.yonedaEquiv (e1 ≫ π) =
        q.app (op ⦋1⦌) ((pullback.snd π q).app (op ⦋1⦌) e) := by
      rw [hProj, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rw [hApp, hDeg]
    have hNat1 : (pullback.snd π q).app (op ⦋1⦌) ((pullback π q).σ 0 ((pullback π q).δ 1 e)) =
        S.σ 0 ((pullback.snd π q).app (op ⦋0⦌) ((pullback π q).δ 1 e)) :=
      NatTrans.naturality_apply (pullback.snd π q) (SimplexCategory.σ (0 : Fin 1)).op _
    have hNat2 : q.app (op ⦋1⦌) (S.σ 0 ((pullback.snd π q).app (op ⦋0⦌) ((pullback π q).δ 1 e))) =
        B.σ 0 (q.app (op ⦋0⦌) ((pullback.snd π q).app (op ⦋0⦌) ((pullback π q).δ 1 e))) :=
      NatTrans.naturality_apply q (SimplexCategory.σ (0 : Fin 1)).op _
    rw [hNat1, hNat2]
    congr 1
    exact (Edge.id (q.app (op ⦋0⦌) ((pullback.snd π q).app (op ⦋0⦌) ((pullback π q).δ 1 e)))).src_eq.symm
  have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
      overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 1 e)) := by
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e1 =
        SSet.yonedaEquiv.symm ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 1 e)) := by
      dsimp only [e1]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    dsimp only [σ, overVertexEdge]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ1,
      simplicialOvercategoryHomEquiv_naturality (SSet.const y) (stdSimplex.δ (1 : Fin 2)) e1,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialJoinStdIso 1 0).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ =
      overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 0 e)) := by
    have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
    simp only [CategoryTheory.Functor.map_id] at hNat
    have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e1 =
        SSet.yonedaEquiv.symm ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 0 e)) := by
      dsimp only [e1]
      rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    dsimp only [σ, overVertexEdge]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ0,
      simplicialOvercategoryHomEquiv_naturality (SSet.const y) (stdSimplex.δ (0 : Fin 2)) e1,
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
      (simplicialJoinStdIso 1 0).hom = _ at hNat
    rw [hNat]
    change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
    congr 2; ext j; fin_cases j <;> rfl
  -- `σ` has `d₂ = id`, `d₀ = v₀`, `d₁ = v₁`, so `homMk v₀ = homMk v₁`!
  let x₀ := B.δ 1 (SSet.yonedaEquiv (e1 ≫ π))
  have hSrc1 : B.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) = x₀ := by
    have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1) =
        stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)
      congr 1; ext j; fin_cases j; rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSimp, Category.assoc, hσ2,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (Edge.id x₀).src_eq
  have hSrc0 : B.δ 1 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) = x₀ := by
    have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0) =
        stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2)
      congr 1; ext j; fin_cases j; rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSimp, Category.assoc, hσ2,
      stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (Edge.id x₀).tgt_eq
  have hTgt1 : B.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) = y := by
    rw [hσ1]; exact (overVertexEdgeStruct y _).tgt_eq
  have hTgt0 : B.δ 0 (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) = y := by
    rw [hσ0]; exact (overVertexEdgeStruct y _).tgt_eq
  let ed1 : B.Edge x₀ y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ σ)) hSrc1 hTgt1
  let ed0 : B.Edge x₀ y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)) hSrc0 hTgt0
  let cs : Edge.CompStruct (Edge.id x₀) ed0 ed1 :=
    Edge.CompStruct.mk (SSet.yonedaEquiv σ)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hσ2, Equiv.apply_symm_apply]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl)
  have hHomEq : HomotopyCategory.homMk ed1 = HomotopyCategory.homMk ed0 := by
    have := HomotopyCategory.homMk_comp_homMk cs
    rw [HomotopyCategory.homMk_id, Category.id_comp] at this
    exact this.symm
  have h1' : SSet.yonedaEquiv.symm ed1.edge = overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 1 e)) := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _; rw [Equiv.symm_apply_apply, hσ1]
  have h0' : SSet.yonedaEquiv.symm ed0.edge = overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 0 e)) := by
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) = _; rw [Equiv.symm_apply_apply, hσ0]
  rw [← h1', ← h0']
  exact hPred ed1 ed0 hHomEq

private theorem isInverseImageOpEdge_pullback_overcategory_fiber_edge
    {S : SSet.{u + 2}} (q : S ⟶ catInfinity.{u + 1}.op) (y : catInfinity.{u + 1}.op _⦋0⦌)
    (e : (pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) q) _⦋1⦌)
    (hDeg : (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌) e =
      (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌)
        ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).σ 0
          ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).δ 1 e))) :
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    isInverseImageOpEdge (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌)
        ((pullback π q).δ 1 e))) ↔
      isInverseImageOpEdge (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌)
        ((pullback π q).δ 0 e))) := by
  exact property_overVertexEdge_pullback_overcategory_fiber_edge isInverseImageOpEdge
    isInverseImageOpEdge_iff_of_homMk_eq q y e hDeg

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_mapped_overVertexEdge_pullback_overcategory_fiber_edge
    {S : SSet.{u + 2}} (q : S ⟶ catInfinity.{u + 1}.op) (y : catInfinity.{u + 1}.op _⦋0⦌)
    (e : (pullback (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)) q) _⦋1⦌)
    (hDeg : (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌) e =
      (pullback.snd (simplicialOvercategoryProjection (SSet.const y)) q).app (op ⦋1⦌)
        ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).σ 0
          ((pullback (simplicialOvercategoryProjection (SSet.const y)) q).δ 1 e))) :
    let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
    let J (a : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op) :=
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv a)))
    J (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 1 e))) ↔
      J (overVertexEdge y ((pullback.fst π q).app (op ⦋0⦌) ((pullback π q).δ 0 e))) := by
  intro π J
  apply property_overVertexEdge_pullback_overcategory_fiber_edge J _ q y e hDeg
  intro x z f g h
  let : catInfinity.{u + 1}.op.Quasicategory := quasicategory_op
  have hE (r : catInfinity.{u + 1}.op.Edge x z) :
      J (SSet.yonedaEquiv.symm r.edge) ↔ IsIso (HomotopyCategory.homMk r) := by
    unfold J
    rw [Equiv.apply_symm_apply]
    exact ⟨isIso_homMk_of_edge_eq _ _ rfl, isIso_homMk_of_edge_eq _ _ rfl⟩
  rw [hE f, hE g, h]

/-- The opposite of a vertex-edge-determined subcomplex is edge-determined in the opposite. -/
private def opSubcomplex {C : SSet.{v}} (A : C.Subcomplex) : C.op.Subcomplex :=
  Subcomplex.range (SSet.opFunctor.map A.ι)

private theorem opSubcomplex_edge_determined {C : SSet.{v}} (A : C.Subcomplex)
    (hA : IsVertexEdgeDetermined A) (n : ℕ) (σ : C.op _⦋n⦌)
    (h : ∀ α : ⦋1⦌ ⟶ ⦋n⦌, C.op.map α.op σ ∈ (opSubcomplex A).obj (op ⦋1⦌)) :
    σ ∈ (opSubcomplex A).obj (op ⦋n⦌) := by
  have hmem : SSet.opObjEquiv σ ∈ A.obj (op ⦋n⦌) := by
    apply hA (SSet.opObjEquiv σ)
    · intro k
      have hk := h (SimplexCategory.const ⦋1⦌ ⦋n⦌ k.rev)
      rcases hk with ⟨τ, hτ⟩
      have h0 : C.op.map (SimplexCategory.δ (1 : Fin 2)).op
          (C.op.map (SimplexCategory.const ⦋1⦌ ⦋n⦌ k.rev).op σ) =
          (SSet.opFunctor.map A.ι).app (op ⦋0⦌) ((A : SSet.{v}).op.δ 1 τ) := by
        rw [← hτ]
        exact (NatTrans.naturality_apply (SSet.opFunctor.map A.ι) (SimplexCategory.δ (1 : Fin 2)).op τ).symm
      have hEqK : C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op (SSet.opObjEquiv σ) =
          SSet.opObjEquiv ((SSet.opFunctor.map A.ι).app (op ⦋0⦌) ((A : SSet.{v}).op.δ 1 τ)) := by
        rw [← h0]
        change C.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ k).op σ =
          (C.map (SimplexCategory.rev.map (SimplexCategory.const ⦋1⦌ ⦋n⦌ k.rev)).op ≫
            C.map (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2))).op) σ
        rw [← C.map_comp, ← op_comp]
        exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋n⦌ ↦ C.map φ.op σ)
          (by
            ext j; fin_cases j
            dsimp only [SimplexCategory.rev, SimplexCategory.const, SimplexCategory.δ,
              SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe, Function.comp_apply,
              OrderHom.coe_mk, Fin.val_rev, Fin.succAboveOrderEmb_apply]
            change k.val = n + 1 - ((n + 1 - (k.val + 1)) + 1)
            omega)
      rw [hEqK]
      exact (SSet.opObjEquiv ((A : SSet.{v}).op.δ 1 τ)).property
    · intro α
      let αRev : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun i ↦ (α.toOrderHom i.rev).rev,
        fun i j hij ↦ Fin.rev_le_rev.2 (α.toOrderHom.monotone (Fin.rev_le_rev.2 hij))⟩
      rcases h αRev with ⟨τ, hτ⟩
      have hEq : C.map α.op (SSet.opObjEquiv σ) =
          SSet.opObjEquiv ((SSet.opFunctor.map A.ι).app (op ⦋1⦌) τ) := by
        rw [hτ]
        exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋n⦌ ↦ C.map φ.op σ)
          (by
            ext j
            change (α.toOrderHom j).val = (((α.toOrderHom j.rev.rev).rev).rev).val
            rw [Fin.rev_rev, Fin.rev_rev])
      rw [hEq]
      exact (SSet.opObjEquiv τ).property
  exact ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv σ, hmem⟩, rfl⟩

private theorem areEquivalentFunctors_of_coefficient_homotopy {A B C D : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    {f₁ : A ⟶ B} {f₀ : A ⟶ C} {i₁ : B ≅ D} {g : C ⟶ D}
    (hg : SSet.categoricalEquivalences g)
    (hHom : AreHomotopic (f₁ ≫ i₁.hom) (f₀ ≫ g)) :
    AreEquivalentFunctors f₁ f₀ := by
  have h1 : AreEquivalentFunctors f₁ (f₁ ≫ i₁.hom) :=
    AreEquivalentFunctors.of_iso (Iso.refl _) i₁ (by simp)
  have h2 : AreEquivalentFunctors (f₀ ≫ g) f₀ :=
    AreEquivalentFunctors.symm
      ⟨𝟙 _, g, SSet.categoricalEquivalences.id_mem _, hg, by rw [Category.id_comp]; exact .refl _⟩
  exact h1.trans ((AreEquivalentFunctors.of_areHomotopic hHom).trans h2)

private theorem isInverseImageCoeffVertex_fiber_edge (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X)
    (e : (MarkedSSet.markedCore (MarkedSSet.coefficientCotensor
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}).left : SSet.{u + 2}) _⦋1⦌)
    (hDeg : (MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
        lTopMarkedFibration.{u}).app (op ⦋1⦌) e =
      (MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
        lTopMarkedFibration.{u}).app (op ⦋1⦌)
        ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor
          ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}).left : SSet.{u + 2}).σ 0
          ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor
            ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}).left : SSet.{u + 2}).δ 1 e))) :
    isInverseImageCoeffVertex X ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}).left : SSet.{u + 2}).δ 1 e) ↔
      isInverseImageCoeffVertex X ((MarkedSSet.markedCore (MarkedSSet.coefficientCotensor
        ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u}).left : SSet.{u + 2}).δ 0 e) := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op
  let p := MarkedSSet.coefficientProjection K lTopMarkedFibration.{u}
  let M : SSet.{u + 2} := MarkedSSet.markedCore (MarkedSSet.coefficientCotensor K lTopMarkedFibration.{u}).left
  let g : (Δ[1] : SSet.{u + 2}) ⟶ S := SSet.yonedaEquiv.symm e ≫ p
  have hgDeg : g = SSet.const (p.app (op ⦋0⦌) (M.δ 1 e)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hDeg]
    have hNat : p.app (op ⦋1⦌) (M.σ 0 (M.δ 1 e)) = S.σ 0 (p.app (op ⦋0⦌) (M.δ 1 e)) :=
      NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op _
    rw [hNat, yonedaEquiv_const_one]; rfl
  have hCartL : IsCartesianFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}
  have : InnerFibration lTopMarkedFibration.{u}.hom.hom := hCartL.innerFibration
  have : X.Quasicategory := hX.quasicategory
  have : K.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  have : K.op.Quasicategory := quasicategory_op
  have hQL (t : (Δ[0] : SSet.{u + 2}) ⟶ S) :
      (pullback lTopMarkedFibration.{u}.hom.hom t).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom t)
  have := hQL (edgeEndpointPoint g 0)
  have := hQL (edgeEndpointPoint g 1)
  have := hQL (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 1 e)))
  have := hQL (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 0 e)))
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 0)).op.Quasicategory := quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom (edgeEndpointPoint g 1)).op.Quasicategory := quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 1 e)))).op.Quasicategory := quasicategory_op
  have : (pullback lTopMarkedFibration.{u}.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) (M.δ 0 e)))).op.Quasicategory := quasicategory_op
  have hEdgeCart : IsCartesianFibration (pullback.snd lTopMarkedFibration.{u}.hom.hom g) :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ g) hCartL
  obtain ⟨gStar, hgStar⟩ :=
    (IntervalCorrespondence.ofEdge lTopMarkedFibration.{u}.hom.hom g).exists_isAssociatedRight hEdgeCart
  have hgEquiv : SSet.categoricalEquivalences gStar := by
    let eL : (Δ[1] : SSet.{u + 2}) ⟶ catInfinity.{u + 1} :=
      opEdgeMap g ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫
        LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}
    obtain ⟨C', D', F', hF'⟩ : ∃ (C' D' : SmallQuasicategory.{u + 1}) (F' : C'.1 ⟶ D'.1),
        eL = catInfinityEdgeOf F' := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    have hEqG : AreEquivalentFunctors gStar ((SSet.uliftFunctor.{u + 2, u + 1}).map F') :=
      classifiesLargeCartesianFibration_lTopMarkedFibration.{u}.areEquivalentFunctors_edge g hgStar hF'
    have hDegL : eL = SSet.const (catInfinity.vertexEquiv.symm C') := by
      have h1 : opEdgeMap g = SSet.const (SSet.opObjEquiv.symm (p.app (op ⦋0⦌) (M.δ 1 e))) := by
        dsimp only [opEdgeMap]; rw [hgDeg]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
      have h2 : eL = SSet.const ((LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}).app (op ⦋0⦌)
          (SSet.opObjEquiv (p.app (op ⦋0⦌) (M.δ 1 e)))) := by
        dsimp only [eL]; rw [h1, SSet.const_comp]; rfl
      have hSrc : stdSimplex.δ (1 : Fin 2) ≫ eL = SSet.const (catInfinity.vertexEquiv.symm C') := by
        rw [hF']; exact catInfinityEdgeOf_source_local F'
      have hEqV : (LTop.{u}.ι ≫ catInfinityOpposite.{u + 1}).app (op ⦋0⦌)
          (SSet.opObjEquiv (p.app (op ⦋0⦌) (M.δ 1 e))) = catInfinity.vertexEquiv.symm C' := by
        rw [h2, SSet.comp_const] at hSrc
        have hy := congrArg SSet.yonedaEquiv hSrc
        simpa [SSet.yonedaEquiv_const] using hy
      rw [h2, hEqV]
    have hIsoF' : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (catInfinityEdgeOf F')))) := by
      rw [← hF', hDegL, yonedaEquiv_const_one]
      exact isIso_homMk_edgeMk'_id (catInfinity.vertexEquiv.symm C')
    have hCatF' : SSet.categoricalEquivalences F' :=
      (isIso_homMk_catInfinity_iff_categoricalEquivalences F').1 hIsoF'
    have : C'.1.Quasicategory := C'.2
    have : D'.1.Quasicategory := D'.2
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj C'.1).Quasicategory := (quasicategory_ulift_iff _).2 C'.2
    have : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D'.1).Quasicategory := (quasicategory_ulift_iff _).2 D'.2
    obtain ⟨a, b, ha, hb, hab⟩ := hEqG
    exact SSet.categoricalEquivalences.of_postcomp _ _ hb
      (categoricalEquivalences_of_areHomotopic hab.symm
        (SSet.categoricalEquivalences.comp_mem _ _ ha (categoricalEquivalences_uliftFunctor_map hCatF')))
  have hHom := areHomotopic_of_coefficientEdge rlp_lTopMarkedFibration.{u} e hgStar
  let i0 := eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
    (edgeEndpointPoint_eq_const_δ p e 0))
  let i1 := eqToIso (congrArg (fun t ↦ pullback lTopMarkedFibration.{u}.hom.hom t)
    (edgeEndpointPoint_eq_const_δ p e 1))
  have hEq : AreEquivalentFunctors
      (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 1 e)))
      (SSet.opFunctor.map (coefficientVertexFunctor rlp_lTopMarkedFibration.{u} (M.δ 0 e))) :=
    (areEquivalentFunctors_of_coefficient_homotopy
      (i₁ := i1) (g := i0.hom ≫ gStar)
      (SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hgEquiv)
      hHom).op
  exact ⟨fun ⟨a, b⟩ ↦ ⟨hEq.preservesSmallColimits_iff.1 a, hEq.isLeftExact_iff.1 b⟩,
    fun ⟨a, b⟩ ↦ ⟨hEq.preservesSmallColimits_iff.2 a, hEq.isLeftExact_iff.2 b⟩⟩

private def vertexRestrictionInclusion {S : SSet.{v}} (P : Over S) (Pred : P.left _⦋0⦌ → Prop) :
    Over.mk ((vertexSubcomplex P.left Pred).ι ≫ P.hom) ⟶ P :=
  Over.homMk (vertexSubcomplex P.left Pred).ι rfl

private theorem exists_vertexRestrictionMap {S : SSet.{v}} {P Q : Over S}
    (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom)
    (f : P ⟶ Q) (hf : RightFibrationPointwiseEquivalence f)
    (PredP : P.left _⦋0⦌ → Prop) (PredQ : Q.left _⦋0⦌ → Prop)
    (hPredQ : ∀ (e : Q.left _⦋1⦌),
      Q.hom.app (op ⦋1⦌) e = Q.hom.app (op ⦋1⦌) (Q.left.σ 0 (Q.left.δ 1 e)) →
      (PredQ (Q.left.δ 1 e) ↔ PredQ (Q.left.δ 0 e)))
    (hMatch : ∀ x : P.left _⦋0⦌, PredP x ↔ PredQ (f.left.app (op ⦋0⦌) x)) :
    let P' := Over.mk ((vertexSubcomplex P.left PredP).ι ≫ P.hom)
    let Q' := Over.mk ((vertexSubcomplex Q.left PredQ).ι ≫ Q.hom)
    ∃ f' : P' ⟶ Q', RightFibrationPointwiseEquivalence f' ∧
      f' ≫ vertexRestrictionInclusion Q PredQ = vertexRestrictionInclusion P PredP ≫ f := by
  refine ⟨_, rightFibrationPointwiseEquivalence_vertexSubcomplex_of_matching
    hP hQ f hf PredP PredQ hPredQ hMatch, ?_⟩
  apply Over.OverMorphism.ext
  have hRange : Subcomplex.range ((vertexSubcomplex P.left PredP).ι ≫ f.left) ≤
      vertexSubcomplex Q.left PredQ := by
    rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
    change PredQ (Q.left.map k.op (f.left.app (op d) σ.val))
    rw [← NatTrans.naturality_apply f.left k.op σ.val]
    exact (hMatch _).1 (σ.property k)
  change Subcomplex.lift ((vertexSubcomplex P.left PredP).ι ≫ f.left) hRange ≫
    (vertexSubcomplex Q.left PredQ).ι = _
  exact Subcomplex.lift_ι _ hRange

/-- A span of right fibrations and its restriction to subcomplexes, with
the two specified commuting inclusion squares. -/
private structure RestrictedRightFibrationSpan {S : SSet.{v}} {P Q P' Q' : Over S}
    (i : P' ⟶ P) (j : Q' ⟶ Q) where
  middle : Over S
  restrictedMiddle : Over S
  inclusion : restrictedMiddle ⟶ middle
  left : middle ⟶ P
  right : middle ⟶ Q
  restrictedLeft : restrictedMiddle ⟶ P'
  restrictedRight : restrictedMiddle ⟶ Q'
  middleRightFibration : rightFibrations middle.hom
  restrictedRightFibration : rightFibrations restrictedMiddle.hom
  restrictedSourceRightFibration : rightFibrations P'.hom
  leftEquivalence : RightFibrationPointwiseEquivalence left
  rightEquivalence : RightFibrationPointwiseEquivalence right
  restrictedLeftEquivalence : RightFibrationPointwiseEquivalence restrictedLeft
  restrictedRightEquivalence : RightFibrationPointwiseEquivalence restrictedRight
  leftSquare : restrictedLeft ≫ i = inclusion ≫ left
  rightSquare : restrictedRight ≫ j = inclusion ≫ right

set_option backward.isDefEq.respectTransparency false in
private theorem homotopicOver_postcompose {S : SSet.{v}} {P Q R : Over S}
    {f g : P ⟶ Q} (H : SimplicialHomotopicOver f g) (r : Q ⟶ R) :
    SimplicialHomotopicOver (f ≫ r) (g ≫ r) := by
  simpa only [Category.id_comp] using homotopicOver_whisker (𝟙 P) r H

set_option backward.isDefEq.respectTransparency false in
private theorem RestrictedRightFibrationSpan.exists_map_transport
    {S T : SSet.{v}} {P Q P' Q' : Over S} {i : P' ⟶ P} {j : Q' ⟶ Q}
    (R : RestrictedRightFibrationSpan i j) (d : T ⟶ S)
    {A : Over T} (s : A ⟶ (Over.pullback d).obj P') :
    ∃ (m : A ⟶ (Over.pullback d).obj R.middle)
      (t : A ⟶ (Over.pullback d).obj Q'),
      SimplicialHomotopicOver (m ≫ (Over.pullback d).map R.left)
        (s ≫ (Over.pullback d).map i) ∧
      m ≫ (Over.pullback d).map R.right = t ≫ (Over.pullback d).map j ∧
      (rightFibrations A.hom → rightFibrations Q'.hom → RightFibrationPointwiseEquivalence s →
        RightFibrationPointwiseEquivalence t) := by
  let U := Over.pullback d
  let f := U.map R.restrictedLeft
  have h₁ : rightFibrations (U.obj R.restrictedMiddle).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) R.restrictedRightFibration
  have h₂ : rightFibrations (U.obj P').hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) R.restrictedSourceRightFibration
  have hf : RightFibrationPointwiseEquivalence f := rightFibrationPointwiseEquivalence_baseChange d
    R.restrictedRightFibration R.restrictedSourceRightFibration R.restrictedLeftEquivalence
  obtain ⟨g, H', H⟩ := ((rightFibrationPointwiseEquivalence_tfae f h₁ h₂).out 1 2).1 hf
  let r := s ≫ g
  refine ⟨r ≫ U.map R.inclusion, r ≫ U.map R.restrictedRight, ?_, ?_, ?_⟩
  · have h : SimplicialHomotopicOver ((r ≫ f) ≫ U.map i) (s ≫ U.map i) := by
      simpa only [r, Category.assoc, Category.comp_id] using homotopicOver_postcompose (H.precomp s) (U.map i)
    have hC : U.map R.restrictedLeft ≫ U.map i = U.map R.inclusion ≫ U.map R.left := by
      exact ((U.map_comp _ _).symm.trans (congrArg U.map R.leftSquare)).trans (U.map_comp _ _)
    have hE : (r ≫ f) ≫ U.map i = (r ≫ U.map R.inclusion) ≫ U.map R.left :=
      (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hC).trans (Category.assoc _ _ _).symm)
    exact hE ▸ h
  · have hC : U.map R.restrictedRight ≫ U.map j = U.map R.inclusion ≫ U.map R.right :=
      ((U.map_comp _ _).symm.trans (congrArg U.map R.rightSquare)).trans (U.map_comp _ _)
    exact (Category.assoc _ _ _).trans ((congrArg (r ≫ ·) hC.symm).trans (Category.assoc _ _ _).symm)
  · intro hA hQ' hs
    have hgInv : HasSimplicialHomotopyInverseOver g := ⟨f, H, H'⟩
    have hg : RightFibrationPointwiseEquivalence g :=
      ((rightFibrationPointwiseEquivalence_tfae g h₂ h₁).out 2 1).1 hgInv
    have h₃ : rightFibrations (U.obj Q').hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ'
    have hRight : RightFibrationPointwiseEquivalence (U.map R.restrictedRight) :=
      rightFibrationPointwiseEquivalence_baseChange d R.restrictedRightFibration hQ' R.restrictedRightEquivalence
    exact rightFibrationPointwiseEquivalence_comp hA h₁ h₃
      (rightFibrationPointwiseEquivalence_comp hA h₂ h₁ hs hg) hRight

private def lTopRestrictedCoefficientSpanType (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X) :=
  let S := (LTop.{u} : SSet.{u + 2}).op
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let w := q.app (op ⦋0⦌) (lTopOpVertex X hX)
  let π := simplicialOvercategoryProjection (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let Q₁ : Over S := (Over.pullback q).obj (Over.mk π)
  let Pred₁ : Q₁.left _⦋0⦌ → Prop := fun h ↦
    isInverseImageOpEdge (overVertexEdge w ((pullback.fst π q).app (op ⦋0⦌) h))
  let Q₃ : Over S := Over.mk (MarkedSSet.coefficientProjection
    ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) lTopMarkedFibration.{u})
  RestrictedRightFibrationSpan (vertexRestrictionInclusion Q₁ Pred₁)
    (vertexRestrictionInclusion Q₃ (isInverseImageCoeffVertex X))

private def LTopRestrictedCoefficientSpanIsoMatching (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X) (R : lTopRestrictedCoefficientSpanType X hX) : Prop :=
  let q := lTopOppositeClassifier.{u}
  let w := q.app (op ⦋0⦌) (lTopOpVertex X hX)
  let π := simplicialOvercategoryProjection
    (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op)
  ∀ x : R.middle.left _⦋0⦌,
    IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge w
      ((pullback.fst π q).app (op ⦋0⦌) (R.left.left.app (op ⦋0⦌) x)))))) →
    categoricalEquivalences (coefficientVertexFunctor rlp_lTopMarkedFibration.{u}
      (R.right.left.app (op ⦋0⦌) x))

private def HasLTopRestrictedCoefficientPostcompAt (v : ((LTop.{u} : SSet.{u + 2}).op) _⦋0⦌) : Prop :=
  let S := (LTop.{u} : SSet.{u + 2}).op
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let c := q.app (op ⦋0⦌) v
  let d : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
  let π := simplicialOvercategoryProjection (SSet.const c : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let Q := (Over.pullback q).obj (Over.mk π)
  let Pred : Q.left _⦋0⦌ → Prop := fun x ↦ isInverseImageOpEdge (overVertexEdge c
    ((pullback.fst π q).app (op ⦋0⦌) x))
  let P' := Over.mk ((vertexSubcomplex Q.left Pred).ι ≫ Q.hom)
  ∃ f : Over.mk (simplicialOvercategoryProjection d) ⟶ P',
    RightFibrationPointwiseEquivalence f ∧
    (f ≫ vertexRestrictionInclusion Q Pred).left ≫ pullback.fst π q =
      simplicialOvercategoryPostcomp d q ≫
        eqToHom (congrArg simplicialOvercategory (SSet.const_comp v q))

set_option maxHeartbeats 600000 in
private theorem rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex X hX) : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)))
      (Over.mk (lTopInverseImageCoeffProj X)) ∧ (∃ R : lTopRestrictedCoefficientSpanType X hX, LTopRestrictedCoefficientSpanIsoMatching X hX R) ∧
      HasLTopRestrictedCoefficientPostcompAt (lTopOpVertex X hX) := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let B := catInfinity.{u + 1}.op
  let q := lTopOppositeClassifier.{u}
  let vX := lTopOpVertex X hX
  let C : SmallQuasicategory.{u + 1} := ⟨X.op, @quasicategory_op _ hX.quasicategory⟩
  let wC := categoricalClassifierVertex C
  let K := (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op
  have : X.Quasicategory := hX.quasicategory
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : S.Quasicategory := quasicategory_op
  have : B.Quasicategory := quasicategory_op
  -- Define the 4 right fibrations over `S`: P₀, P₁, P₂, P₃
  let π₀ := simplicialOvercategoryProjection (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ S)
  let P₀ : Over S := Over.mk π₀
  let π₁_B := simplicialOvercategoryProjection (SSet.const (q.app (op ⦋0⦌) vX) : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let Q₁ : Over S := (Over.pullback q).obj (Over.mk π₁_B)
  let Pred₁ : Q₁.left _⦋0⦌ → Prop := fun h ↦
    isInverseImageOpEdge (overVertexEdge (q.app (op ⦋0⦌) vX) ((pullback.fst π₁_B q).app (op ⦋0⦌) h))
  let P₁ : Over S := Over.mk ((vertexSubcomplex Q₁.left Pred₁).ι ≫ Q₁.hom)
  let π₂_B := simplicialOvercategoryProjection (SSet.const wC : (Δ[0] : SSet.{u + 2}) ⟶ B)
  let Q₂ : Over S := classifierCoefficientOver q C
  let Pred₂ : Q₂.left _⦋0⦌ → Prop := fun h ↦
    isInverseImageOpEdge (overVertexEdge wC ((pullback.fst π₂_B q).app (op ⦋0⦌) h))
  let P₂ : Over S := Over.mk ((vertexSubcomplex Q₂.left Pred₂).ι ≫ Q₂.hom)
  let P₃ : Over S := Over.mk (lTopInverseImageCoeffProj X)
  have hR_Q1 : rightFibrations Q₁.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hR_Q2 : rightFibrations Q₂.hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hR_P0 : rightFibrations P₀.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hR_P3 : rightFibrations P₃.hom := rightFibrations_lTopInverseImageCoeffProj X hX
  -- Helper: Pred_y on `q^*(B_{/y})` is closed under all edges over `LTopᵒᵖ`
  have hPredClosed (y : B _⦋0⦌) :
      let πy := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)
      ∀ (e : (pullback πy q) _⦋1⦌),
        isInverseImageOpEdge (overVertexEdge y ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 0 e))) →
        isInverseImageOpEdge (overVertexEdge y ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 1 e))) := by
    intro πy e h0
    let e1 : (Δ[1] : SSet.{u + 2}) ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B) :=
      SSet.yonedaEquiv.symm e ≫ pullback.fst πy q
    let σ : (Δ[2] : SSet.{u + 2}) ⟶ B :=
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const y) Δ[1] e1).val
    -- `σ` has `d₂ = e_S ≫ q`, `d₀ = edge(δ 0 e)`, `d₁ = edge(δ 1 e)`, so `op(d₁) ~ op(d₀) ≫ op(e_S ≫ q)`!
    let σOp : (Δ[2] : SSet.{u + 2}) ⟶ catInfinity.{u + 1} :=
      (stdSimplex.opIso ⦋2⦌).inv ≫ SSet.opFunctor.map σ ≫ SSet.opFunctorCompOpFunctorIso.hom.app _
    have hFace (i : Fin 3) :
        stdSimplex.δ i ≫ σOp =
          opEdgeMap (stdSimplex.δ i.rev ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ := by
      dsimp only [σOp, opEdgeMap]
      rw [← Category.assoc, ← Category.assoc]
      congr 1; rw [SSet.opFunctor.map_comp (stdSimplex.δ i.rev) σ]
      have hIso : stdSimplex.δ i ≫ (stdSimplex.opIso ⦋2⦌).inv =
          (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.δ i.rev) := by
        apply SSet.yonedaEquiv.injective
        apply (SSet.opObjEquiv (X := (Δ[2] : SSet.{u + 2}))).injective
        apply stdSimplex.objEquiv.injective
        ext t; fin_cases i <;> fin_cases t <;> rfl
      rw [← Category.assoc, hIso, Category.assoc]
    have hσ2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e ≫ pullback.snd πy q ≫ q := by
      have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
        change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
        congr 1; ext j; fin_cases j <;> rfl
      dsimp only [σ]
      rw [← Category.assoc, hInl, ← simplicialOvercategoryProjection_homEquiv (SSet.const y) e1]
      dsimp only [e1]; rw [Category.assoc, pullback.condition]
    have hσ1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
        overVertexEdge y ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 1 e)) := by
      have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
      simp only [CategoryTheory.Functor.map_id] at hNat
      have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ e1 =
          SSet.yonedaEquiv.symm ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 1 e)) := by
        dsimp only [e1]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      dsimp only [σ, overVertexEdge]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ1,
        simplicialOvercategoryHomEquiv_naturality (SSet.const y) (stdSimplex.δ (1 : Fin 2)) e1,
        ← Category.assoc, ← Category.assoc]
      congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (simplicialJoinStdIso 1 0).hom = _ at hNat
      rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
      congr 2; ext j; fin_cases j <;> rfl
    have hσ0 : stdSimplex.δ (0 : Fin 3) ≫ σ =
        overVertexEdge y ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 0 e)) := by
      have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
      simp only [CategoryTheory.Functor.map_id] at hNat
      have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ e1 =
          SSet.yonedaEquiv.symm ((pullback.fst πy q).app (op ⦋0⦌) ((pullback πy q).δ 0 e)) := by
        dsimp only [e1]; rw [← Category.assoc, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
      dsimp only [σ, overVertexEdge]
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← hδ0,
        simplicialOvercategoryHomEquiv_naturality (SSet.const y) (stdSimplex.δ (0 : Fin 2)) e1,
        ← Category.assoc, ← Category.assoc]
      congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
        (simplicialJoinStdIso 1 0).hom = _ at hNat
      rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
      congr 2; ext j; fin_cases j <;> rfl
    obtain ⟨C₀, C₁, f, hf⟩ : ∃ (C₀ C₁ : SmallQuasicategory.{u + 1}) (f : C₀.1 ⟶ C₁.1),
        stdSimplex.δ (2 : Fin 3) ≫ σOp = catInfinityEdgeOf f :=
      ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨C₂, g, hg⟩ : ∃ (C₂ : SmallQuasicategory.{u + 1}) (g : C₁.1 ⟶ C₂.1),
        stdSimplex.δ (0 : Fin 3) ≫ σOp = catInfinityEdgeOf g := by
      have hSrc : catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σOp)) = C₁ := by
        have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 0) =
            stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2)
          congr 1; ext j; fin_cases j; rfl
        rw [← Category.assoc, hSimp, Category.assoc, hf,
          catInfinityEdgeOf_target_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      obtain ⟨g, hg⟩ := exists_eq_catInfinityEdgeOf (stdSimplex.δ (0 : Fin 3) ≫ σOp) hSrc rfl
      exact ⟨_, g, hg⟩
    obtain ⟨h, hh⟩ : ∃ (h : C₀.1 ⟶ C₂.1), stdSimplex.δ (1 : Fin 3) ≫ σOp = catInfinityEdgeOf h := by
      have hSrc : catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σOp)) = C₀ := by
        have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 1) =
            stdSimplex.map (SimplexCategory.δ 1 ≫ SimplexCategory.δ 2)
          congr 1; ext j; fin_cases j; rfl
        rw [← Category.assoc, hSimp, Category.assoc, hf,
          catInfinityEdgeOf_source_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      have hTgt : catInfinity.vertexEquiv
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σOp)) = C₂ := by
        have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          change stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 1) =
            stdSimplex.map (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0)
          congr 1
        rw [← Category.assoc, hSimp, Category.assoc, hg,
          catInfinityEdgeOf_target_local, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
      exact exists_eq_catInfinityEdgeOf (stdSimplex.δ (1 : Fin 3) ≫ σOp) hSrc hTgt
    have : C₀.1.Quasicategory := C₀.2
    have : C₁.1.Quasicategory := C₁.2
    have : C₂.1.Quasicategory := C₂.2
    have : C₀.1.op.Quasicategory := quasicategory_op
    have : C₁.1.op.Quasicategory := quasicategory_op
    have : C₂.1.op.Quasicategory := quasicategory_op
    have hHom := catInfinity_twoSimplex_areHomotopic σOp hf hg hh
    have hf0 : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map f) ∧
        IsLeftExact (SSet.opFunctor.map f) := by
      have hfEq : opEdgeMap (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
          catInfinityEdgeOf f := (hFace 2).symm.trans hf
      rw [← isInverseImageOpEdge_iff_functor (stdSimplex.δ (0 : Fin 3) ≫ σ) hfEq, hσ0]
      exact h0
    have hg0 : PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map g) ∧
        IsLeftExact (SSet.opFunctor.map g) := by
      have hgEq : opEdgeMap (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
          catInfinityEdgeOf g := (hFace 0).symm.trans hg
      rw [← isInverseImageOpEdge_iff_functor (stdSimplex.δ (2 : Fin 3) ≫ σ) hgEq, hσ2]
      let eS : (Δ[1] : SSet.{u + 2}) ⟶ S := SSet.yonedaEquiv.symm e ≫ pullback.snd πy q
      have hq : eS ≫ q = (eS ≫ SSet.opFunctor.map LTop.{u}.ι) ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1} := by
        dsimp only [q, lTopOppositeClassifier]; rw [SSet.opFunctor.map_comp, ← Category.assoc]
      change isInverseImageOpEdge (eS ≫ q)
      rw [hq]
      refine (isInverseImageOpEdge_op_catInfinityOpposite_iff (eS ≫ SSet.opFunctor.map LTop.{u}.ι) ?_ ?_).2 ?_
      · exact ((SSet.opObjEquiv (edgeVertex eS 0))).property
      · exact ((SSet.opObjEquiv (edgeVertex eS 1))).property
      · have hL : opEdgeMap (eS ≫ SSet.opFunctor.map LTop.{u}.ι) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
            opEdgeMap eS ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫ LTop.{u}.ι := by
          dsimp only [opEdgeMap]
          rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
          have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality LTop.{u}.ι
          change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map eS ≫
              (SSet.opFunctor ⋙ SSet.opFunctor).map LTop.{u}.ι ≫
              SSet.opFunctorCompOpFunctorIso.hom.app largeCatInfinity.{u} = _
          rw [hNat]; simp only [Category.assoc]; rfl
        rw [hL, SSet.yonedaEquiv_comp]; exact Subtype.property _
    have hhEq : opEdgeMap (stdSimplex.δ (1 : Fin 3) ≫ σ) ≫ SSet.opFunctorCompOpFunctorIso.hom.app _ =
        catInfinityEdgeOf h := (hFace 1).symm.trans hh
    rw [← hσ1, isInverseImageOpEdge_iff_functor _ hhEq]
    have hEqH := (AreEquivalentFunctors.of_areHomotopic hHom).op
    rw [SSet.opFunctor.map_comp] at hEqH
    exact ⟨hEqH.preservesSmallColimits_iff.2 (preservesSmallColimits_comp hf0.1 hg0.1),
      hEqH.isLeftExact_iff.2 (hf0.2.comp hg0.2)⟩
  have hR_P1 : rightFibrations P₁.hom := rightFibrations_vertexSubcomplex_comp hR_Q1 (hPredClosed _)
  have hR_P2 : rightFibrations P₂.hom := rightFibrations_vertexSubcomplex_comp hR_Q2 (hPredClosed _)
  let Q₃ : Over S := Over.mk (MarkedSSet.coefficientProjection K lTopMarkedFibration.{u})
  let Pred₃ := isInverseImageCoeffVertex X
  have hR_Q3 : rightFibrations Q₃.hom :=
    MarkedSSet.rightFibrations_coefficientProjection K _ rlp_lTopMarkedFibration.{u}
  obtain ⟨f₂₃, hf₂₃, hf₂₃_comm⟩ :=
    exists_vertexRestrictionMap hR_Q2 hR_Q3 (lTopCoeffComparison X hX)
      (rightFibrationPointwiseEquivalence_lTopCoeffComparison X hX)
      Pred₂ Pred₃ (isInverseImageCoeffVertex_fiber_edge X hX)
      (fun h ↦ (lTopCoeffComparison_vertex_matching X hX h).1.symm)
  have hZig23 : RightFibrationZigzag P₂ P₃ := .of_pointwise hR_P2 hR_P3 f₂₃ hf₂₃
  -- Bridge 2 uses the equivalence between the two opposite coefficient vertices.
  have hZig12 : RightFibrationZigzag P₁ P₂ ∧
      ∃ R : lTopRestrictedCoefficientSpanType X hX, LTopRestrictedCoefficientSpanIsoMatching X hX R := by
    have hHomVert : AreHomotopic
        (SSet.const (q.app (op ⦋0⦌) vX) : (Δ[0] : SSet.{u + 2}) ⟶ B)
        (SSet.const wC) := by
      have hOpp := areHomotopic_const_comp_catInfinityOpposite (T := (Δ[0] : SSet.{u + 2}))
        ⟨X, hX.quasicategory⟩
      have hOpp' := hOpp.op
      have hLeft : (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map ((SSet.const (catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩) :
            (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}) ≫ catInfinityOpposite.{u + 1}) =
          SSet.const (q.app (op ⦋0⦌) vX) := by
        rw [SSet.opFunctor.map_comp, ← Category.assoc]
        have hc : (stdSimplex.opIso ⦋0⦌).inv ≫
            SSet.opFunctor.map (SSet.const (catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩) :
              (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}) =
            SSet.const (SSet.opObjEquiv.symm (catInfinity.vertexEquiv.symm ⟨X, hX.quasicategory⟩)) := by
          rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
        rw [hc, SSet.const_comp]; rfl
      have hRight : (stdSimplex.opIso ⦋0⦌).inv ≫
          SSet.opFunctor.map (SSet.const (catInfinity.vertexEquiv.symm (oppositeQuasicategory ⟨X, hX.quasicategory⟩)) :
            (Δ[0] : SSet.{u + 2}) ⟶ catInfinity.{u + 1}) = SSet.const wC := by
        rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
      rw [← hLeft, ← hRight]
      exact hOpp'.comp_left (stdSimplex.opIso ⦋0⦌).inv
    obtain ⟨eX, heX0, heX1, heXInv⟩ := exists_equivalenceEdge_of_areHomotopic_const hHomVert
    let π_eX := simplicialOvercategoryProjection eX
    let Q₁₂ : Over S := (Over.pullback q).obj (Over.mk π_eX)
    have hR_eX : rightFibrations π_eX :=
      (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
    have hR_Q12 : rightFibrations Q₁₂.hom :=
      rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hR_eX
    let toSrc_B : Over.mk π_eX ⟶ Over.mk π₁_B :=
      Over.homMk (overEdgeToSource eX ≫ (eqToIso (congrArg (fun y ↦ simplicialOvercategory
        (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) heX0)).hom) (by
          change (overEdgeToSource eX ≫ _) ≫ π₁_B = π_eX
          have hEq : ∀ {y₁ y₂ : B _⦋0⦌} (hy : y₁ = y₂),
              (eqToIso (congrArg (fun y ↦ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) hy)).hom ≫
                simplicialOvercategoryProjection (SSet.const y₂) =
              simplicialOvercategoryProjection (SSet.const y₁) := by rintro _ _ rfl; simp
          rw [Category.assoc, hEq heX0, overEdgeToSource, simplicialOvercategoryRestrict_projection])
    let toTgt_B : Over.mk π_eX ⟶ Over.mk π₂_B :=
      Over.homMk (overEdgeToTarget eX ≫ (eqToIso (congrArg (fun y ↦ simplicialOvercategory
        (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) heX1)).hom) (by
          change (overEdgeToTarget eX ≫ _) ≫ π₂_B = π_eX
          have hEq : ∀ {y₁ y₂ : B _⦋0⦌} (hy : y₁ = y₂),
              (eqToIso (congrArg (fun y ↦ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) hy)).hom ≫
                simplicialOvercategoryProjection (SSet.const y₂) =
              simplicialOvercategoryProjection (SSet.const y₁) := by rintro _ _ rfl; simp
          rw [Category.assoc, hEq heX1, overEdgeToTarget, simplicialOvercategoryRestrict_projection])
    have hPW_src : RightFibrationPointwiseEquivalence ((Over.pullback q).map toSrc_B) := by
      refine rightFibrationPointwiseEquivalence_baseChange q hR_eX
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) ?_
      refine (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence toSrc_B hR_eX
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))).2 ?_
      have : SimplicialMap.IsCategoricalEquivalence (overEdgeToSource eX) :=
        (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
          (categoricalEquivalences_overEdgeToSource eX)
      exact this.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
    have hPW_tgt : RightFibrationPointwiseEquivalence ((Over.pullback q).map toTgt_B) := by
      refine rightFibrationPointwiseEquivalence_baseChange q hR_eX
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) ?_
      refine (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence toTgt_B hR_eX
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))).2 ?_
      have : SimplicialMap.IsCategoricalEquivalence (overEdgeToTarget eX) :=
        (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
          (categoricalEquivalences_overEdgeToTarget_of_invStruct_local eX heXInv)
      exact this.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
    let Pred₁₂ : Q₁₂.left _⦋0⦌ → Prop := fun h ↦
      Pred₁ (((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) h)
    have hMatch12 : ∀ h : Q₁₂.left _⦋0⦌,
        (Pred₁ (((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) h) ↔
          Pred₂ (((Over.pullback q).map toTgt_B).left.app (op ⦋0⦌) h)) ∧
        (IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge (q.app (op ⦋0⦌) vX)
          ((pullback.fst π₁_B q).app (op ⦋0⦌) (((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) h)))))) ↔
          IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (overVertexEdge wC
            ((pullback.fst π₂_B q).app (op ⦋0⦌) (((Over.pullback q).map toTgt_B).left.app (op ⦋0⦌) h))))))) := by
      intro h
      let u := (pullback.fst π_eX q).app (op ⦋0⦌) h
      let σ : (Δ[2] : SSet.{u + 2}) ⟶ B :=
        (simplicialJoinStdIso 0 1).inv ≫ (simplicialOvercategoryVertexEquiv eX u).val
      have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ = eX := by
        dsimp only [σ]; rw [← Category.assoc]
        have hJoin : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[1] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 1]
          change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
          congr 1; ext j; fin_cases j <;> rfl
        rw [hJoin]; exact (simplicialOvercategoryVertexEquiv eX u).property
      have hRestr (k : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) (r : (Δ[0] : SSet.{u + 2}) ⟶ B) (hk : k ≫ eX = r) :
          (simplicialOvercategoryVertexEquiv r
            ((simplicialOvercategoryRestrict (p := eX) (r := r) k hk).app (op ⦋0⦌) u)).val =
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ k) ≫
              (simplicialOvercategoryVertexEquiv eX u).val := by
        have h1 : SSet.yonedaEquiv.symm
            ((simplicialOvercategoryRestrict (p := eX) (r := r) k hk).app (op ⦋0⦌) u) =
            SSet.yonedaEquiv.symm u ≫ simplicialOvercategoryRestrict (p := eX) (r := r) k hk := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rw [simplicialOvercategoryVertexEquiv_apply, h1, simplicialOvercategoryHomEquiv_restrict,
          ← simplicialOvercategoryVertexEquiv_apply]
      have hOverEq : ∀ {y₁ y₂ : B _⦋0⦌} (hy : y₁ = y₂)
          (v : (simplicialOvercategory (SSet.const y₁ : (Δ[0] : SSet.{u + 2}) ⟶ B)) _⦋0⦌),
          overVertexEdge y₂ ((eqToIso (congrArg (fun y ↦ simplicialOvercategory
            (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) hy)).hom.app (op ⦋0⦌) v) =
          overVertexEdge y₁ v := by
        rintro _ _ rfl _; rfl
      have hSrcFst : (pullback.fst π₁_B q).app (op ⦋0⦌) (((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) h) =
          toSrc_B.left.app (op ⦋0⦌) u :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.lift_fst (pullback.fst π_eX q ≫ toSrc_B.left) (pullback.snd π_eX q)
            (by rw [Category.assoc, show toSrc_B.left ≫ π₁_B = π_eX from Over.w toSrc_B, pullback.condition])) (op ⦋0⦌)) h
      have hTgtFst : (pullback.fst π₂_B q).app (op ⦋0⦌) (((Over.pullback q).map toTgt_B).left.app (op ⦋0⦌) h) =
          toTgt_B.left.app (op ⦋0⦌) u :=
        ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.lift_fst (pullback.fst π_eX q ≫ toTgt_B.left) (pullback.snd π_eX q)
            (by rw [Category.assoc, show toTgt_B.left ≫ π₂_B = π_eX from Over.w toTgt_B, pullback.condition])) (op ⦋0⦌)) h
      have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ =
          overVertexEdge (q.app (op ⦋0⦌) vX) ((pullback.fst π₁_B q).app (op ⦋0⦌)
            (((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) h)) := by
        rw [hSrcFst]
        change stdSimplex.δ (2 : Fin 3) ≫ σ = overVertexEdge _
          ((eqToIso (congrArg (fun y ↦ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) heX0)).hom.app (op ⦋0⦌)
            ((overEdgeToSource eX).app (op ⦋0⦌) u))
        rw [hOverEq heX0]
        dsimp only [σ, overVertexEdge, overEdgeToSource]
        rw [hRestr, ← Category.assoc, ← Category.assoc]
        congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hNat := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
        simp only [CategoryTheory.Functor.map_id] at hNat
        change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom = _ at hNat
        rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
        congr 2; ext j; fin_cases j <;> rfl
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
          overVertexEdge wC ((pullback.fst π₂_B q).app (op ⦋0⦌)
            (((Over.pullback q).map toTgt_B).left.app (op ⦋0⦌) h)) := by
        rw [hTgtFst]
        change stdSimplex.δ (1 : Fin 3) ≫ σ = overVertexEdge _
          ((eqToIso (congrArg (fun y ↦ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ B)) heX1)).hom.app (op ⦋0⦌)
            ((overEdgeToTarget eX).app (op ⦋0⦌) u))
        rw [hOverEq heX1]
        dsimp only [σ, overVertexEdge, overEdgeToTarget]
        rw [hRestr, ← Category.assoc, ← Category.assoc]
        congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hNat := simplicialJoinStdIso_naturality (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
        simp only [CategoryTheory.Functor.map_id] at hNat
        change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
          (simplicialJoinStdIso 0 1).hom = _ at hNat
        rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
        congr 2; ext j; fin_cases j <;> rfl
      have heXIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ σ)))) := by
        rw [h0]
        exact (isIso_homMk_iff_nonempty_invStruct _).2 heXInv
      constructor
      · change isInverseImageOpEdge _ ↔ isInverseImageOpEdge _
        rw [← h2, ← h1]
        exact isInverseImageOpEdge_iff_of_twoSimplex heXIso
      · rw [← h2, ← h1]
        exact isIso_dualFace_iff_of_twoSimplex σ heXIso
    let P₁₂ : Over S := Over.mk ((vertexSubcomplex Q₁₂.left Pred₁₂).ι ≫ Q₁₂.hom)
    have hR_P12 : rightFibrations P₁₂.hom := by
      refine rightFibrations_vertexSubcomplex_comp hR_Q12 fun e he ↦ ?_
      let e1 := ((Over.pullback q).map toSrc_B).left.app (op ⦋1⦌) e
      have hδ1 : ((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) (Q₁₂.left.δ 1 e) = Q₁.left.δ 1 e1 :=
        NatTrans.naturality_apply ((Over.pullback q).map toSrc_B).left (SimplexCategory.δ (1 : Fin 2)).op e
      have hδ0 : ((Over.pullback q).map toSrc_B).left.app (op ⦋0⦌) (Q₁₂.left.δ 0 e) = Q₁.left.δ 0 e1 :=
        NatTrans.naturality_apply ((Over.pullback q).map toSrc_B).left (SimplexCategory.δ (0 : Fin 2)).op e
      dsimp only [Pred₁₂] at he ⊢
      rw [hδ1]; rw [hδ0] at he
      exact hPredClosed _ e1 he
    let f₁ := (Over.pullback q).map toSrc_B
    let f₂ := (Over.pullback q).map toTgt_B
    obtain ⟨f₁', hf₁', hc₁⟩ := exists_vertexRestrictionMap hR_Q12 hR_Q1
      f₁ hPW_src Pred₁₂ Pred₁
      (fun e hDeg ↦ isInverseImageOpEdge_pullback_overcategory_fiber_edge q _ e hDeg)
      (fun _ ↦ Iff.rfl)
    obtain ⟨f₂', hf₂', hc₂⟩ := exists_vertexRestrictionMap hR_Q12 hR_Q2
      f₂ hPW_tgt Pred₁₂ Pred₂
      (fun e hDeg ↦ isInverseImageOpEdge_pullback_overcategory_fiber_edge q _ e hDeg)
      (fun h ↦ (hMatch12 h).1)
    refine ⟨(RightFibrationZigzag.of_pointwise hR_P12 hR_P1 f₁' hf₁').symm.trans
      (RightFibrationZigzag.of_pointwise hR_P12 hR_P2 f₂' hf₂'), ?_⟩
    let R : lTopRestrictedCoefficientSpanType X hX := by
      refine ⟨Q₁₂, P₁₂, vertexRestrictionInclusion Q₁₂ Pred₁₂,
        f₁, f₂ ≫ lTopCoeffComparison X hX, f₁', f₂' ≫ f₂₃,
        hR_Q12, hR_P12, hR_P1, hPW_src, ?_, hf₁', ?_, hc₁, ?_⟩
      · exact rightFibrationPointwiseEquivalence_comp hR_Q12 hR_Q2 hR_Q3 hPW_tgt
          (rightFibrationPointwiseEquivalence_lTopCoeffComparison X hX)
      · exact rightFibrationPointwiseEquivalence_comp hR_P12 hR_P2 hR_P3 hf₂' hf₂₃
      · rw [Category.assoc, hf₂₃_comm, ← Category.assoc, hc₂, Category.assoc]
    refine ⟨R, ?_⟩
    intro h hIso
    exact (lTopCoeffComparison_vertex_matching X hX (f₂.left.app (op ⦋0⦌) h)).2
      ((hMatch12 h).2.1 hIso)
  -- Bridge 1: `P₀ ⟶ P₁` via `q : S ⟶ B`
  have hPost01 : HasLTopRestrictedCoefficientPostcompAt (lTopOpVertex X hX) := by
    let postQ : simplicialOvercategory (SSet.const vX : (Δ[0] : SSet.{u + 2}) ⟶ S) ⟶
        simplicialOvercategory (SSet.const (q.app (op ⦋0⦌) vX) : (Δ[0] : SSet.{u + 2}) ⟶ B) :=
      simplicialOvercategoryPostcomp (SSet.const vX) q ≫
        (eqToIso (congrArg simplicialOvercategory (SSet.const_comp vX q))).hom
    have hPostProj : postQ ≫ π₁_B = π₀ ≫ q := by
      dsimp only [postQ]
      have hEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ B} (hp : p₁ = p₂),
          (eqToIso (congrArg simplicialOvercategory hp)).hom ≫ simplicialOvercategoryProjection p₂ =
            simplicialOvercategoryProjection p₁ := by rintro _ _ rfl; simp
      rw [Category.assoc, hEq (SSet.const_comp vX q)]
      exact simplicialOvercategoryPostcomp_projection (SSet.const vX) q
    let toQ1 : P₀.left ⟶ Q₁.left := pullback.lift postQ π₀ hPostProj
    have hToQ1_mem : Subcomplex.range toQ1 ≤ vertexSubcomplex Q₁.left Pred₁ := by
      rintro d _ ⟨σ, rfl⟩ k
      change isInverseImageOpEdge (overVertexEdge (q.app (op ⦋0⦌) vX)
        ((pullback.fst π₁_B q).app (op ⦋0⦌) (Q₁.left.map k.op (toQ1.app d σ))))
      rw [← NatTrans.naturality_apply toQ1 k.op σ]
      let u : P₀.left _⦋0⦌ := P₀.left.map k.op σ
      have hFst : (pullback.fst π₁_B q).app (op ⦋0⦌) (toQ1.app (op ⦋0⦌) u) =
          postQ.app (op ⦋0⦌) u :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst postQ π₀ hPostProj) (op ⦋0⦌)) u
      rw [hFst]
      have hEdge : overVertexEdge (q.app (op ⦋0⦌) vX) (postQ.app (op ⦋0⦌) u) =
          overVertexEdge vX u ≫ q := by
        dsimp only [overVertexEdge, postQ]
        have hPostEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ B} (hp : p₁ = p₂)
            (w : (simplicialOvercategory p₁) _⦋0⦌),
            (simplicialOvercategoryVertexEquiv p₂ ((eqToIso (congrArg simplicialOvercategory hp)).hom.app (op ⦋0⦌) w)).val =
              (simplicialOvercategoryVertexEquiv p₁ w).val := by rintro _ _ rfl _; rfl
        change (simplicialJoinStdIso 0 0).inv ≫
          (simplicialOvercategoryVertexEquiv (SSet.const (q.app (op ⦋0⦌) vX))
            ((eqToIso (congrArg simplicialOvercategory (SSet.const_comp vX q))).hom.app (op ⦋0⦌)
              ((simplicialOvercategoryPostcomp (SSet.const vX) q).app (op ⦋0⦌) u))).val = _
        rw [hPostEq (SSet.const_comp vX q), simplicialOvercategoryVertexEquiv_apply_val,
          ← SSet.yonedaEquiv_symm_comp, simplicialOvercategoryHomEquiv_postcomp,
          ← simplicialOvercategoryVertexEquiv_apply_val, Category.assoc]
      rw [hEdge]
      have hq : overVertexEdge vX u ≫ q =
          (overVertexEdge vX u ≫ SSet.opFunctor.map LTop.{u}.ι) ≫ SSet.opFunctor.map catInfinityOpposite.{u + 1} := by
        dsimp only [q, lTopOppositeClassifier]; rw [SSet.opFunctor.map_comp, Category.assoc]
      rw [hq]
      refine (isInverseImageOpEdge_op_catInfinityOpposite_iff _ ?_ ?_).2 ?_
      · exact (SSet.opObjEquiv (edgeVertex (overVertexEdge vX u) 0)).property
      · exact (SSet.opObjEquiv (edgeVertex (overVertexEdge vX u) 1)).property
      · have hL : opEdgeMap (overVertexEdge vX u ≫ SSet.opFunctor.map LTop.{u}.ι) ≫
            SSet.opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1} =
            opEdgeMap (overVertexEdge vX u) ≫ SSet.opFunctorCompOpFunctorIso.hom.app (LTop.{u} : SSet.{u + 2}) ≫
              LTop.{u}.ι := by
          dsimp only [opEdgeMap]
          rw [SSet.opFunctor.map_comp, Category.assoc, Category.assoc]
          have hNat := SSet.opFunctorCompOpFunctorIso.hom.naturality LTop.{u}.ι
          change (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (overVertexEdge vX u) ≫
              (SSet.opFunctor ⋙ SSet.opFunctor).map LTop.{u}.ι ≫
              SSet.opFunctorCompOpFunctorIso.hom.app largeCatInfinity.{u} = _
          rw [hNat]; simp only [Category.assoc]; rfl
        rw [hL, SSet.yonedaEquiv_comp]; exact Subtype.property _
    let toP1 : P₀ ⟶ P₁ := Over.homMk (Subcomplex.lift toQ1 hToQ1_mem) (by
      change Subcomplex.lift toQ1 hToQ1_mem ≫ (vertexSubcomplex Q₁.left Pred₁).ι ≫ Q₁.hom = π₀
      rw [Subcomplex.lift_ι_assoc]
      exact pullback.lift_snd postQ π₀ hPostProj)
    have hToP : (toP1 ≫ vertexRestrictionInclusion Q₁ Pred₁).left ≫ pullback.fst π₁_B q = postQ := by
      change (Subcomplex.lift toQ1 hToQ1_mem ≫ (vertexSubcomplex Q₁.left Pred₁).ι) ≫
        pullback.fst π₁_B q = postQ
      rw [Subcomplex.lift_ι]
      exact pullback.lift_fst postQ π₀ hPostProj
    refine ⟨toP1, fun s ↦ ?_, hToP⟩
    let sv : S _⦋0⦌ := SSet.yonedaEquiv s
    have hsEq : SSet.const sv = s := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    -- Identify the fiber map over `s` with `rightMappingSpaceMap q sv vX` landing in `vertexSubcomplex`!
    let e0 : pullback P₀.hom s ≅ rightMappingSpace sv vX :=
      pullback.congrHom rfl hsEq.symm
    let eQ1 : pullback Q₁.hom s ≅ rightMappingSpace (q.app (op ⦋0⦌) sv) (q.app (op ⦋0⦌) vX) :=
      pullbackLeftPullbackSndIso π₁_B q s ≪≫
        pullback.congrHom rfl (by rw [← hsEq, SSet.const_comp])
    let PredRM : (rightMappingSpace (q.app (op ⦋0⦌) sv) (q.app (op ⦋0⦌) vX)) _⦋0⦌ → Prop :=
      fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge)
    let e1 : pullback P₁.hom s ≅
        (vertexSubcomplex (rightMappingSpace (q.app (op ⦋0⦌) sv) (q.app (op ⦋0⦌) vX)) PredRM : SSet.{u + 2}) :=
      vertexSubcomplexPullbackIso (P := Q₁) Pred₁ s ≪≫
        { hom := Subcomplex.lift ((vertexSubcomplex (pullback Q₁.hom s) _).ι ≫ eQ1.hom) (by
            rintro d _ ⟨σ, rfl⟩ k
            change PredRM ((rightMappingSpace _ _).map k.op (eQ1.hom.app d σ.val))
            rw [← NatTrans.naturality_apply eQ1.hom k.op σ.val]
            have hσk := σ.property k
            change isInverseImageOpEdge (overVertexEdge (q.app (op ⦋0⦌) vX)
              ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                ((pullback Q₁.hom s).map k.op σ.val)))) at hσk
            have hEqEdge : SSet.yonedaEquiv.symm
                  (rightMappingSpaceEdgeEquiv _ _ (eQ1.hom.app (op ⦋0⦌) ((pullback Q₁.hom s).map k.op σ.val))).edge =
                overVertexEdge (q.app (op ⦋0⦌) vX)
                  ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                    ((pullback Q₁.hom s).map k.op σ.val))) := by
              have hFstEq : eQ1.hom ≫ pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
                  pullback.fst Q₁.hom s ≫ pullback.fst π₁_B q := by
                dsimp only [eQ1]
                rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
                exact pullbackLeftPullbackSndIso_hom_fst π₁_B q s
              have hv := rightMappingSpaceHomEquiv_vertex (eQ1.hom.app (op ⦋0⦌) ((pullback Q₁.hom s).map k.op σ.val))
              have hFstV : SSet.yonedaEquiv.symm (eQ1.hom.app (op ⦋0⦌) ((pullback Q₁.hom s).map k.op σ.val)) ≫
                  pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
                  SSet.yonedaEquiv.symm ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                    ((pullback Q₁.hom s).map k.op σ.val))) := by
                rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hFstEq, ← Category.assoc,
                  SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
              rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, hFstV,
                ← simplicialOvercategoryVertexEquiv_apply_val] at hv
              dsimp only [overVertexEdge]
              rw [hv, Iso.inv_hom_id_assoc]
            dsimp only [PredRM]; rwa [hEqEdge])
          inv := Subcomplex.lift ((vertexSubcomplex _ PredRM).ι ≫ eQ1.inv) (by
            rintro d _ ⟨σ, rfl⟩ k
            change isInverseImageOpEdge (overVertexEdge (q.app (op ⦋0⦌) vX)
              ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                ((pullback Q₁.hom s).map k.op (eQ1.inv.app d σ.val)))))
            rw [← NatTrans.naturality_apply eQ1.inv k.op σ.val]
            have hσk := σ.property k
            change isInverseImageOpEdge (SSet.yonedaEquiv.symm
              (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).map k.op σ.val)).edge) at hσk
            let w := (rightMappingSpace _ _).map k.op σ.val
            have hEqEdge : SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge =
                overVertexEdge (q.app (op ⦋0⦌) vX)
                  ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                    (eQ1.inv.app (op ⦋0⦌) w))) := by
              have hFstEq : eQ1.inv ≫ pullback.fst Q₁.hom s ≫ pullback.fst π₁_B q =
                  pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) := by
                rw [Iso.inv_comp_eq]; dsimp only [eQ1]
                rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
                exact (pullbackLeftPullbackSndIso_hom_fst π₁_B q s).symm
              have hv := rightMappingSpaceHomEquiv_vertex w
              have hFstV : SSet.yonedaEquiv.symm w ≫ pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
                  SSet.yonedaEquiv.symm ((pullback.fst π₁_B q).app (op ⦋0⦌) ((pullback.fst Q₁.hom s).app (op ⦋0⦌)
                    (eQ1.inv.app (op ⦋0⦌) w))) := by
                rw [← hFstEq, ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
                  SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
              rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, hFstV,
                ← simplicialOvercategoryVertexEquiv_apply_val] at hv
              dsimp only [overVertexEdge]
              rw [hv, Iso.inv_hom_id_assoc]
            rwa [← hEqEdge])
          hom_inv_id := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
            exact ConcreteCategory.congr_hom (NatTrans.congr_app eQ1.hom_inv_id d) σ.val
          inv_hom_id := by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; apply Subtype.ext
            exact ConcreteCategory.congr_hom (NatTrans.congr_app eQ1.inv_hom_id d) σ.val }
    -- Factor `rightMappingSpaceMap q sv vX` through `opSubcomplex LTop.{u}` and `opFunctor.map catInfinityOpposite`
    let Aop := opSubcomplex LTop.{u}
    have : Mono (SSet.opFunctor.map LTop.{u}.ι) := inferInstance
    have : Mono (Subcomplex.toRange (SSet.opFunctor.map LTop.{u}.ι)) :=
      mono_of_mono_fac (Subcomplex.toRange_ι (SSet.opFunctor.map LTop.{u}.ι))
    have hIsoAop : IsIso (Subcomplex.toRange (SSet.opFunctor.map LTop.{u}.ι)) :=
      isIso_of_mono_of_epi _
    let hAop_iso : S ≅ (Aop : SSet.{u + 2}) :=
      @asIso _ _ _ _ (Subcomplex.toRange (SSet.opFunctor.map LTop.{u}.ι)) hIsoAop
    let sv' : (Aop : SSet.{u + 2}) _⦋0⦌ := hAop_iso.hom.app (op ⦋0⦌) sv
    let vX' : (Aop : SSet.{u + 2}) _⦋0⦌ := hAop_iso.hom.app (op ⦋0⦌) vX
    have hIncl : hAop_iso.hom ≫ Aop.ι = SSet.opFunctor.map LTop.{u}.ι :=
      Subcomplex.toRange_ι (SSet.opFunctor.map LTop.{u}.ι)
    let PredA : (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) _⦋0⦌ → Prop :=
      fun w ↦ (rightMappingSpaceEdgeEquiv _ _ w).edge ∈ Aop.obj (op ⦋1⦌)
    have hRange : Subcomplex.range (rightMappingSpaceMap Aop.ι sv' vX') =
        vertexSubcomplex (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) PredA := by
      rw [range_rightMappingSpaceMap_ι Aop (opSubcomplex_edge_determined LTop.{u} isVertexEdgeDetermined_LTop)]
      ext d σ
      rfl
    have hMonoRM : Mono (rightMappingSpaceMap Aop.ι sv' vX') := mono_rightMappingSpaceMap_ι Aop sv' vX'
    let isoA : rightMappingSpace sv' vX' ≅
        (vertexSubcomplex (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) PredA : SSet.{u + 2}) :=
      asIso (Subcomplex.toRange (rightMappingSpaceMap Aop.ι sv' vX')) ≪≫ Subcomplex.eqToIso hRange
    let opp := SSet.opFunctor.map catInfinityOpposite.{u + 1}
    have hOppFF : SimplicialMap.IsFullyFaithful opp :=
      CompactlyGeneratedLocalization.isFullyFaithful_of_categoricalEquivalences
        categoricalEquivalences_op_catInfinityOpposite.{u}
    have hOppHE : HasSimplicialHomotopyInverse
        (rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap opp).1 hOppFF _ _
    have hMatchOpp (w : (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) _⦋0⦌) :
        PredA w ↔
          isInverseImageOpEdge (SSet.yonedaEquiv.symm
            (rightMappingSpaceEdgeEquiv _ _
              ((rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')).app (op ⦋0⦌) w)).edge) := by
      let ew : (Δ[1] : SSet.{u + 2}) ⟶ B := SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge
      have hMapEq : SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _
            ((rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')).app (op ⦋0⦌) w)).edge =
          ew ≫ opp := by
        rw [rightMappingSpaceEdgeEquiv_map]
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hMapEq]
      have h0 : SSet.opObjEquiv (edgeVertex ew 0) ∈ LTop.{u}.obj (op ⦋0⦌) := by
        have hSrc : edgeVertex ew 0 = Aop.ι.app (op ⦋0⦌) sv' := by
          have h1 := congrArg SSet.yonedaEquiv (edgeVertex_δ_one ew)
          rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h1
          exact h1.symm.trans (rightMappingSpaceEdgeEquiv _ _ w).src_eq
        rw [hSrc]
        have : Aop.ι.app (op ⦋0⦌) sv' = (SSet.opFunctor.map LTop.{u}.ι).app (op ⦋0⦌) sv :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hIncl (op ⦋0⦌)) sv
        rw [this]; exact (SSet.opObjEquiv sv).property
      have h1 : SSet.opObjEquiv (edgeVertex ew 1) ∈ LTop.{u}.obj (op ⦋0⦌) := by
        have hTgt : edgeVertex ew 1 = Aop.ι.app (op ⦋0⦌) vX' := by
          have h1 := congrArg SSet.yonedaEquiv (edgeVertex_δ_zero ew)
          rw [SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] at h1
          exact h1.symm.trans (rightMappingSpaceEdgeEquiv _ _ w).tgt_eq
        rw [hTgt]
        have : Aop.ι.app (op ⦋0⦌) vX' = (SSet.opFunctor.map LTop.{u}.ι).app (op ⦋0⦌) vX :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hIncl (op ⦋0⦌)) vX
        rw [this]; exact (SSet.opObjEquiv vX).property
      rw [isInverseImageOpEdge_op_catInfinityOpposite_iff ew h0 h1]
      have hYon : SSet.yonedaEquiv (opEdgeMap ew ≫ SSet.opFunctorCompOpFunctorIso.hom.app _) =
          SSet.opObjEquiv (rightMappingSpaceEdgeEquiv _ _ w).edge := by
        rw [yonedaEquiv_opEdgeMap_comp_opOpIso]; dsimp only [ew]; rw [Equiv.apply_symm_apply]
      constructor
      · rintro ⟨τ, hτ⟩
        rw [hYon, ← hτ]
        exact (SSet.opObjEquiv τ).property
      · intro hMem
        have hMem' : SSet.opObjEquiv (rightMappingSpaceEdgeEquiv _ _ w).edge ∈ LTop.{u}.obj (op ⦋1⦌) := by
          rwa [← hYon]
        exact ⟨SSet.opObjEquiv.symm ⟨SSet.opObjEquiv (rightMappingSpaceEdgeEquiv _ _ w).edge, hMem'⟩, rfl⟩
    have hEdgeRM (e : (rightMappingSpace (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv'))
        (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX'))) _⦋1⦌) :
        isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _
          ((rightMappingSpace _ _).δ 1 e)).edge) ↔
        isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _
          ((rightMappingSpace _ _).δ 0 e)).edge) := by
      have hHomEq : HomotopyCategory.homMk (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 1 e)) =
          HomotopyCategory.homMk (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 0 e)) := by
        let q1 := rightMappingSpaceHomEquiv Δ[1] _ _ (SSet.yonedaEquiv.symm e)
        let σ : (Δ[2] : SSet.{u + 2}) ⟶ B := (simplicialJoinStdIso 1 0).inv ≫ q1.val
        have h2 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.const (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv')) := by
          dsimp only [σ]; rw [← Category.assoc]
          have hInl : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
              simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
            change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
            congr 1; ext j; fin_cases j <;> rfl
          rw [hInl, q1.property.1]
        have h1 : stdSimplex.δ (1 : Fin 3) ≫ σ =
            SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 1 e)).edge := by
          have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
          simp only [CategoryTheory.Functor.map_id] at hNat
          have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
              SSet.yonedaEquiv.symm ((rightMappingSpace _ _).δ 1 e) := stdSimplex.δ_comp_yonedaEquiv_symm _ _
          have hv := rightMappingSpaceHomEquiv_vertex ((rightMappingSpace _ _).δ 1 e)
          rw [← hδ1, rightMappingSpaceHomEquiv_naturality] at hv
          have hv' : (simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q1.val) =
              SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 1 e)).edge :=
            (Iso.inv_comp_eq (simplicialJoinStdIso 0 0)).2 hv
          dsimp only [σ]; rw [← hv', ← Category.assoc, ← Category.assoc]
          congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          change simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
            (simplicialJoinStdIso 1 0).hom = _ at hNat
          rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) = _
          congr 2; ext j; fin_cases j <;> rfl
        have h0 : stdSimplex.δ (0 : Fin 3) ≫ σ =
            SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 0 e)).edge := by
          have hNat := simplicialJoinStdIso_naturality (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
          simp only [CategoryTheory.Functor.map_id] at hNat
          have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e =
              SSet.yonedaEquiv.symm ((rightMappingSpace _ _).δ 0 e) := stdSimplex.δ_comp_yonedaEquiv_symm _ _
          have hv := rightMappingSpaceHomEquiv_vertex ((rightMappingSpace _ _).δ 0 e)
          rw [← hδ0, rightMappingSpaceHomEquiv_naturality] at hv
          have hv' : (simplicialJoinStdIso 0 0).inv ≫
              (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫ q1.val) =
              SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 0 e)).edge :=
            (Iso.inv_comp_eq (simplicialJoinStdIso 0 0)).2 hv
          dsimp only [σ]; rw [← hv', ← Category.assoc, ← Category.assoc]
          congr 1; rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          change simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 2})) ≫
            (simplicialJoinStdIso 1 0).hom = _ at hNat
          rw [hNat]; change (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) = _
          congr 2; ext j; fin_cases j <;> rfl
        let cs : Edge.CompStruct (Edge.id _)
            (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 0 e))
            (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).δ 1 e)) :=
          Edge.CompStruct.mk (SSet.yonedaEquiv σ)
            (by
              rw [← stdSimplex.yonedaEquiv_δ_comp, h2]
              exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ ↦ B.map φ.op (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv')))
                (by ext j; fin_cases j <;> rfl))
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, h0, Equiv.apply_symm_apply])
            (by rw [← stdSimplex.yonedaEquiv_δ_comp, h1, Equiv.apply_symm_apply])
        have hc := HomotopyCategory.homMk_comp_homMk cs
        rw [HomotopyCategory.homMk_id, Category.id_comp] at hc
        exact hc.symm
      exact isInverseImageOpEdge_iff_of_homMk_eq _ _ hHomEq
    have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    have : (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')).KanComplex :=
      kanComplex_pullback_of_rightFibrations _
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
    have : (rightMappingSpace (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv'))
        (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX'))).KanComplex :=
      kanComplex_pullback_of_rightFibrations _
        ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) _
    have hEdgePredA : ∀ e : (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) _⦋1⦌,
        PredA ((rightMappingSpace _ _).δ 0 e) ↔ PredA ((rightMappingSpace _ _).δ 1 e) := by
      intro e
      let fRM := rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')
      have h1 := (hEdgeRM (fRM.app (op ⦋1⦌) e)).symm
      have hδ1 : (rightMappingSpace _ _).δ 1 (fRM.app (op ⦋1⦌) e) =
          fRM.app (op ⦋0⦌) ((rightMappingSpace _ _).δ 1 e) :=
        (NatTrans.naturality_apply fRM (SimplexCategory.δ (1 : Fin 2)).op e).symm
      have hδ0 : (rightMappingSpace _ _).δ 0 (fRM.app (op ⦋1⦌) e) =
          fRM.app (op ⦋0⦌) ((rightMappingSpace _ _).δ 0 e) :=
        (NatTrans.naturality_apply fRM (SimplexCategory.δ (0 : Fin 2)).op e).symm
      rw [hδ1, hδ0] at h1
      exact (hMatchOpp _).trans (h1.trans (hMatchOpp _).symm)
    have hOppSubHE := hasSimplicialHomotopyInverse_vertexSubcomplex_of_matching
      (P := PredA) (Q := fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge))
      hOppHE hEdgePredA (fun e ↦ (hEdgeRM e).symm) hMatchOpp
    have hqApp1 : opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv') = q.app (op ⦋0⦌) sv := by
      have : hAop_iso.hom ≫ Aop.ι ≫ opp = q := by
        rw [← Category.assoc, hIncl]; exact (SSet.opFunctor.map_comp _ _).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) sv
    have hqApp2 : opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX') = q.app (op ⦋0⦌) vX := by
      have : hAop_iso.hom ≫ Aop.ι ≫ opp = q := by
        rw [← Category.assoc, hIncl]; exact (SSet.opFunctor.map_comp _ _).symm
      exact ConcreteCategory.congr_hom (NatTrans.congr_app this (op ⦋0⦌)) vX
    let eqRM : (vertexSubcomplex (rightMappingSpace (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv'))
          (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX')))
          (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge)) : SSet.{u + 2}) ≅
        (vertexSubcomplex (rightMappingSpace (q.app (op ⦋0⦌) sv) (q.app (op ⦋0⦌) vX)) PredRM : SSet.{u + 2}) :=
      eqToIso (by rw [hqApp1, hqApp2])
    let isoRM_S : rightMappingSpace sv vX ≅ rightMappingSpace sv' vX' :=
      { hom := rightMappingSpaceMap hAop_iso.hom sv vX
        inv := rightMappingSpaceMap hAop_iso.inv sv' vX' ≫
          eqToHom (congrArg₂ (rightMappingSpace (C := S))
            (ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) sv)
            (ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) vX))
        hom_inv_id := by
          apply (rightMappingSpaceHomEquiv _ _ _).injective; apply Subtype.ext
          have hEq : ∀ {a₁ a₂ b₁ b₂ : S _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
              (f : rightMappingSpace sv vX ⟶ rightMappingSpace a₁ b₁),
              (rightMappingSpaceHomEquiv _ a₂ b₂ (f ≫ eqToHom (congrArg₂ rightMappingSpace ha hb))).val =
                (rightMappingSpaceHomEquiv _ a₁ b₁ f).val := by rintro _ _ _ _ rfl rfl _; simp
          have hsv : hAop_iso.inv.app (op ⦋0⦌) sv' = sv :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) sv
          have hvX : hAop_iso.inv.app (op ⦋0⦌) vX' = vX :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) vX
          rw [← Category.assoc, hEq hsv hvX, rightMappingSpaceMap_homEquiv,
            ← Category.id_comp (rightMappingSpaceMap hAop_iso.hom sv vX),
            rightMappingSpaceMap_homEquiv, Category.assoc, hAop_iso.hom_inv_id, Category.comp_id]
        inv_hom_id := by
          apply (rightMappingSpaceHomEquiv _ _ _).injective; apply Subtype.ext
          have hEq : ∀ {a₁ a₂ b₁ b₂ : S _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
              (f : rightMappingSpace sv' vX' ⟶ rightMappingSpace a₁ b₁),
              (rightMappingSpaceHomEquiv _ _ _ (f ≫ eqToHom (congrArg₂ rightMappingSpace ha hb) ≫
                rightMappingSpaceMap hAop_iso.hom a₂ b₂)).val =
                (rightMappingSpaceHomEquiv _ a₁ b₁ f).val ≫ hAop_iso.hom := by
            rintro _ _ _ _ rfl rfl _; rw [eqToHom_refl, Category.id_comp, rightMappingSpaceMap_homEquiv]
          have hsv : hAop_iso.inv.app (op ⦋0⦌) sv' = sv :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) sv
          have hvX : hAop_iso.inv.app (op ⦋0⦌) vX' = vX :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hAop_iso.hom_inv_id (op ⦋0⦌)) vX
          rw [Category.assoc, hEq hsv hvX, ← Category.id_comp (rightMappingSpaceMap hAop_iso.inv sv' vX'),
            rightMappingSpaceMap_homEquiv, Category.assoc, hAop_iso.inv_hom_id, Category.comp_id] }
    have hOppSubMem : Subcomplex.range ((vertexSubcomplex
          (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) PredA).ι ≫
          rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) ≤
        vertexSubcomplex (rightMappingSpace (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv'))
          (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX')))
          (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge)) := by
      rintro ⟨d⟩ _ ⟨σ, rfl⟩ k
      change isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _
        ((rightMappingSpace _ _).map k.op
          ((rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')).app (op d) σ.val))).edge)
      rw [← NatTrans.naturality_apply (rightMappingSpaceMap opp _ _) k.op σ.val]
      exact (hMatchOpp _).1 (σ.property k)
    have hFactor : e0.inv ≫ ((Over.pullback s).map toP1).left ≫ e1.hom =
        isoRM_S.hom ≫ isoA.hom ≫
          Subcomplex.lift ((vertexSubcomplex _ PredA).ι ≫
            rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) hOppSubMem ≫
          eqRM.hom := by
      apply (cancel_mono (vertexSubcomplex _ PredRM).ι).1
      apply (rightMappingSpaceHomEquiv _ _ _).injective
      apply Subtype.ext
      have hLHS : (rightMappingSpaceHomEquiv _ _ _
            (e0.inv ≫ ((Over.pullback s).map toP1).left ≫ e1.hom ≫ (vertexSubcomplex _ PredRM).ι)).val =
          (rightMappingSpaceHomEquiv _ sv vX (𝟙 (rightMappingSpace sv vX))).val ≫ q := by
        have hFst : (e0.inv ≫ ((Over.pullback s).map toP1).left ≫ e1.hom ≫ (vertexSubcomplex _ PredRM).ι) ≫
            pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
            pullback.fst π₀ (SSet.const sv) ≫ postQ := by
          have h1 : (e1.hom ≫ (vertexSubcomplex _ PredRM).ι) ≫
              pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
              pullback.fst P₁.hom s ≫ (vertexSubcomplex Q₁.left Pred₁).ι ≫ pullback.fst π₁_B q := by
            have heQ1_fst : eQ1.hom ≫ pullback.fst π₁_B (SSet.const (q.app (op ⦋0⦌) sv)) =
                pullback.fst Q₁.hom s ≫ pullback.fst π₁_B q := by
              dsimp only [eQ1]
              rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst, Category.comp_id]
              exact pullbackLeftPullbackSndIso_hom_fst π₁_B q s
            have hSub1 : e1.hom ≫ (vertexSubcomplex _ PredRM).ι =
                (vertexSubcomplexPullbackIso (P := Q₁) Pred₁ s).hom ≫
                  (vertexSubcomplex (pullback Q₁.hom s) _).ι ≫ eQ1.hom := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
            have hSub2 : (vertexSubcomplexPullbackIso (P := Q₁) Pred₁ s).hom ≫
                (vertexSubcomplex (pullback Q₁.hom s) _).ι ≫ pullback.fst Q₁.hom s =
                pullback.fst P₁.hom s ≫ (vertexSubcomplex Q₁.left Pred₁).ι := by
              have hLift : (vertexSubcomplexPullbackIso (P := Q₁) Pred₁ s).hom ≫
                  (vertexSubcomplex (pullback Q₁.hom s) _).ι =
                  pullback.lift (pullback.fst P₁.hom s ≫ (vertexSubcomplex Q₁.left Pred₁).ι)
                    (pullback.snd P₁.hom s) (by
                      rw [Category.assoc]
                      exact pullback.condition (f := P₁.hom) (g := s)) := by
                apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro σ; rfl
              rw [← Category.assoc, hLift, pullback.lift_fst]
            rw [hSub1, Category.assoc, Category.assoc, heQ1_fst, ← Category.assoc _ (pullback.fst Q₁.hom s),
              ← Category.assoc (vertexSubcomplexPullbackIso _ _).hom, hSub2, Category.assoc]
          have hpbFst : ((Over.pullback s).map toP1).left ≫ pullback.fst P₁.hom s =
              pullback.fst P₀.hom s ≫ toP1.left := pullback.lift_fst _ _ _
          have htoP1 : toP1.left ≫ (vertexSubcomplex Q₁.left Pred₁).ι = toQ1 :=
            Subcomplex.lift_ι toQ1 hToQ1_mem
          have htoQ1 : toQ1 ≫ pullback.fst π₁_B q = postQ := pullback.lift_fst postQ π₀ hPostProj
          rw [Category.assoc, Category.assoc, h1, ← Category.assoc ((Over.pullback s).map toP1).left,
            hpbFst, Category.assoc, ← Category.assoc toP1.left, htoP1, htoQ1]
          have he0_fst : e0.inv ≫ pullback.fst P₀.hom s = pullback.fst π₀ (SSet.const sv) := by
            dsimp only [e0, P₀, Over.mk_hom]
            rw [pullback.congrHom_inv, pullback.lift_fst, Category.comp_id]
          rw [← Category.assoc e0.inv, he0_fst]
        have hPostEq : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 2}) ⟶ B} (hp : p₁ = p₂)
            (g : rightMappingSpace sv vX ⟶ simplicialOvercategory p₁),
            (simplicialOvercategoryHomEquiv p₂ _ (g ≫ (eqToIso (congrArg simplicialOvercategory hp)).hom)).val =
              (simplicialOvercategoryHomEquiv p₁ _ g).val := by rintro _ _ rfl _; simp
        rw [rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, hFst]
        dsimp only [postQ]
        rw [← Category.assoc, hPostEq (SSet.const_comp vX q), simplicialOvercategoryHomEquiv_postcomp,
          rightMappingSpaceHomEquiv_val, simplicialOvercategoryFiberHomEquiv_val, Category.id_comp]
      have hRHS : (rightMappingSpaceHomEquiv _ _ _
            ((isoRM_S.hom ≫ isoA.hom ≫ Subcomplex.lift _ hOppSubMem ≫ eqRM.hom) ≫
              (vertexSubcomplex _ PredRM).ι)).val =
          (rightMappingSpaceHomEquiv _ sv vX (𝟙 (rightMappingSpace sv vX))).val ≫ q := by
        have hEqTr : ∀ {x₁ x₂ y₁ y₂ : B _⦋0⦌} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (g : rightMappingSpace sv vX ⟶
              (vertexSubcomplex (rightMappingSpace x₁ y₁)
                (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge)) : SSet.{u + 2})),
            (rightMappingSpaceHomEquiv _ x₂ y₂ (g ≫ (eqToIso (by rw [hx, hy])).hom ≫
              (vertexSubcomplex (rightMappingSpace x₂ y₂)
                (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv x₂ y₂ w).edge))).ι)).val =
            (rightMappingSpaceHomEquiv _ x₁ y₁ (g ≫
              (vertexSubcomplex (rightMappingSpace x₁ y₁)
                (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv x₁ y₁ w).edge))).ι)).val := by
          rintro _ _ _ _ rfl rfl _; simp
        have hStep1 := hEqTr hqApp1 hqApp2
          (isoRM_S.hom ≫ isoA.hom ≫ Subcomplex.lift ((vertexSubcomplex _ PredA).ι ≫
            rightMappingSpaceMap opp (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) hOppSubMem)
        have hAssoc1 : (isoRM_S.hom ≫ isoA.hom ≫ Subcomplex.lift _ hOppSubMem ≫ eqRM.hom) ≫
            (vertexSubcomplex _ PredRM).ι =
            (isoRM_S.hom ≫ isoA.hom ≫ Subcomplex.lift _ hOppSubMem) ≫ eqRM.hom ≫
              (vertexSubcomplex _ PredRM).ι := by simp only [Category.assoc]
        rw [hAssoc1, hStep1, Category.assoc, Category.assoc, Subcomplex.lift_ι,
          ← Category.assoc isoA.hom,
          show isoA.hom ≫ (vertexSubcomplex _ PredA).ι = rightMappingSpaceMap Aop.ι sv' vX' by
            dsimp only [isoA]; simp,
          ← Category.assoc isoRM_S.hom, rightMappingSpaceMap_homEquiv,
          rightMappingSpaceMap_homEquiv, Category.assoc]
        have hIsoHom : (rightMappingSpaceHomEquiv _ sv' vX' isoRM_S.hom).val =
            (rightMappingSpaceHomEquiv _ sv vX (𝟙 (rightMappingSpace sv vX))).val ≫ hAop_iso.hom := by
          change (rightMappingSpaceHomEquiv _ _ _ (rightMappingSpaceMap hAop_iso.hom sv vX)).val = _
          rw [← Category.id_comp (rightMappingSpaceMap hAop_iso.hom sv vX), rightMappingSpaceMap_homEquiv]
        rw [hIsoHom, Category.assoc]
        have hqEq : hAop_iso.hom ≫ Aop.ι ≫ opp = q := by
          rw [← Category.assoc, hIncl]; exact (SSet.opFunctor.map_comp _ _).symm
        rw [hqEq]
      simpa only [Category.assoc] using hLHS.trans hRHS.symm
    have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    have : (pullback P₀.hom s).KanComplex := kanComplex_pullback_of_rightFibrations _ hR_P0 _
    have : (pullback P₁.hom s).KanComplex := kanComplex_pullback_of_rightFibrations _ hR_P1 _
    have : (rightMappingSpace sv vX).KanComplex := kanComplex_of_iso e0
    have : (rightMappingSpace sv' vX').KanComplex := kanComplex_of_iso isoRM_S
    have : (vertexSubcomplex (rightMappingSpace (Aop.ι.app (op ⦋0⦌) sv') (Aop.ι.app (op ⦋0⦌) vX')) PredA : SSet.{u + 2}).KanComplex :=
      kanComplex_of_iso isoA
    have : (vertexSubcomplex (rightMappingSpace (q.app (op ⦋0⦌) sv) (q.app (op ⦋0⦌) vX)) PredRM : SSet.{u + 2}).KanComplex :=
      kanComplex_of_iso e1
    have : (vertexSubcomplex (rightMappingSpace (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) sv'))
        (opp.app (op ⦋0⦌) (Aop.ι.app (op ⦋0⦌) vX')))
        (fun w ↦ isInverseImageOpEdge (SSet.yonedaEquiv.symm (rightMappingSpaceEdgeEquiv _ _ w).edge)) : SSet.{u + 2}).KanComplex :=
      kanComplex_of_iso eqRM.symm
    have : IsIso isoRM_S.hom := Iso.isIso_hom isoRM_S
    have hCompHE : HasSimplicialHomotopyInverse
        (e0.inv ≫ ((Over.pullback s).map toP1).left ≫ e1.hom) := by
      rw [hFactor]
      exact hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso isoRM_S.hom)
        (hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso isoA.hom)
          (hasSimplicialHomotopyInverse_comp_v hOppSubHE
            (hasSimplicialHomotopyInverse_of_isIso eqRM.hom)))
    have h2 := hasSimplicialHomotopyInverse_of_comp_left_v
      (hasSimplicialHomotopyInverse_of_isIso e0.inv) hCompHE
    exact hasSimplicialHomotopyInverse_of_comp_right_v
      (hasSimplicialHomotopyInverse_of_isIso e1.hom) h2
  obtain ⟨f, hf, hfe⟩ := hPost01
  have hZig01 : RightFibrationZigzag P₀ P₁ := .of_pointwise hR_P0 hR_P1 f hf
  exact ⟨hZig01.trans (hZig12.1.trans hZig23), hZig12.2, f, hf, hfe⟩

set_option maxHeartbeats 400000 in
/-- **Theorem A.** For every `u`-small ∞-topos `X`, the point overcategory `(LTop.{u}.op)_{/ v_X^op}`
is connected by a `RightFibrationZigzag` over `(LTop.{u}).op` to the inverse-image coefficient
right fibration `lTopInverseImageCoeffProj X : lTopInverseImageCoeffSub X ⟶ LTopᵒᵖ`. -/
theorem rightFibrationZigzag_overcategory_lTopInverseImageCoeff (X : SSet.{u + 1})
    (hX : IsInfinityTopos.{u, u + 1} X) :
    RightFibrationZigzag
      (Over.mk (simplicialOvercategoryProjection
        (SSet.const (lTopOpVertex X hX) : (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)))
      (Over.mk (lTopInverseImageCoeffProj X)) := by
  exact (rightFibrationZigzag_overcategory_lTopInverseImageCoeff_with_span X hX).1

/-! ### Spaces corollary: `lTopInverseImageCoeffProj spaces.{u}` is a trivial Kan fibration -/

/-- **Corollary.** The inverse-image coefficient right fibration
`lTopInverseImageCoeffProj spaces.{u} : lTopInverseImageCoeffSub spaces.{u} ⟶ (LTop.{u}).op`
is a trivial Kan fibration (every ∞-topos admits a contractible space of inverse-image functors
from `𝒮`, HTT Proposition 6.3.4.1). -/
theorem trivialKanFibrations_lTopInverseImageCoeff_spaces :
    trivialKanFibrations (lTopInverseImageCoeffProj spaces.{u}) := by
  have hRF : rightFibrations (lTopInverseImageCoeffProj spaces.{u}) :=
    rightFibrations_lTopInverseImageCoeffProj spaces.{u} isInfinityTopos_spaces.{u}
  refine trivialKanFibrations_of_isRightFibration_of_contractibleFibers _
    ((isRightFibration_iff_rightFibrations _).2 hRF) ?_
  have hZig := rightFibrationZigzag_overcategory_lTopInverseImageCoeff
    spaces.{u} isInfinityTopos_spaces.{u}
  refine hZig.hasSimplicialHomotopyInverse_terminal_iff.1 fun s ↦ ?_
  have hInit : IsInitial (LTop.{u} : SSet.{u + 2}) (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}) := by
    rw [lTopVertex_spaces]; exact isInitial_spaces_LTop.{u}
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let sv := SSet.yonedaEquiv s
  have hsEq : SSet.const sv = s := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have hTrivL : trivialKanFibrations (terminal.from (leftMappingSpace
      (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}) (SSet.opObjEquiv sv))) :=
    (isInitial_iff_trivialKanFibrations_leftMappingSpace _).1 hInit (SSet.opObjEquiv sv)
  let eIso : pullback (simplicialOvercategoryProjection
      (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)) s ≅
      (leftMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}) (SSet.opObjEquiv sv)).op :=
    pullback.congrHom rfl hsEq.symm ≪≫
      eqToIso (by
        change rightMappingSpace sv (SSet.opObjEquiv.symm (lTopVertex spaces.{u} isInfinityTopos_spaces.{u})) =
          rightMappingSpace (SSet.opObjEquiv.symm (SSet.opObjEquiv sv))
            (SSet.opObjEquiv.symm (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}))
        rw [Equiv.symm_apply_apply]) ≪≫
      (SSet.opFunctorCompOpFunctorIso.app _).symm ≪≫
      (SSet.opFunctor.mapIso
        (leftMappingSpaceIsoOpRightMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u})
          (SSet.opObjEquiv sv))).symm
  have hTrivOp : trivialKanFibrations (terminal.from
      (leftMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}) (SSet.opObjEquiv sv)).op) := by
    have h1 : trivialKanFibrations (SSet.opFunctor.map
        (terminal.from (leftMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u})
          (SSet.opObjEquiv sv)))) := by
      rw [trivialKanFibrations, ← SSet.rlp_monomorphisms] at hTrivL ⊢
      exact (LeanFormalizations.Quasicategories.rlp_monomorphisms_op_iff _).2 hTrivL
    let eTerm : (⊤_ SSet.{u + 2}).op ≅ ⊤_ SSet.{u + 2} :=
      SSet.opFunctor.mapIso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).symm ≪≫
        stdSimplex.opIso ⦋0⦌ ≪≫ stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
    have hArr : Arrow.mk (terminal.from _) ≅ Arrow.mk (SSet.opFunctor.map
        (terminal.from (leftMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u})
          (SSet.opObjEquiv sv)))) :=
      Arrow.isoMk (Iso.refl _) eTerm.symm (by
        simp only [Iso.refl_hom, Category.id_comp]
        apply (cancel_mono eTerm.hom).1
        rw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
        exact terminalIsTerminal.hom_ext _ _)
    exact (trivialKanFibrations.arrow_mk_iso_iff hArr).2 h1
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : (pullback (simplicialOvercategoryProjection
      (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)) s).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)) s
  have : (leftMappingSpace (lTopVertex spaces.{u} isInfinityTopos_spaces.{u}) (SSet.opObjEquiv sv)).op.KanComplex :=
    kanComplex_of_iso eIso
  have : (⊤_ SSet.{u + 2}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal)
  have hComp : eIso.hom ≫ terminal.from _ = terminal.from _ := terminalIsTerminal.hom_ext _ _
  change HasSimplicialHomotopyInverse (terminal.from (pullback (simplicialOvercategoryProjection
      (SSet.const (lTopOpVertex spaces.{u} isInfinityTopos_spaces.{u}) :
        (Δ[0] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}).op)) s))
  rw [← hComp]
  exact hasSimplicialHomotopyInverse_comp_v (hasSimplicialHomotopyInverse_of_isIso eIso.hom)
    ((trivialKanFibrations_terminal_from_iff_hasSimplicialHomotopyInverse _).1 hTrivOp)

end

end HigherToposTheory.ToposShape
