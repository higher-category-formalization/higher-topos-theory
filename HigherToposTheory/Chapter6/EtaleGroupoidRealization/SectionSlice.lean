module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.OneFace
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter4.OppositeSectionSpaces
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProduct
import all HigherToposTheory.Chapter4.ParametrizedFatUndercategorySections
import HigherToposTheory.Chapter4.RelativeSectionFatUndercategory
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import all HigherToposTheory.Chapter6.CartesianSectionsTransport

/-!
# Cartesian sections of the relative slice at U in HTT 6.3.5.13 (b″)

For HTT Theorem 6.3.5.13 groupoid case `(b″)` (April 9, 2017, printed pp. 625–626),
using the one-face identification of `OneFace.lean`, this module proves the comparison
between Cartesian sections of the relative slice at `U` (and hence of the one-face of
`ShiftSlice`) and the slice of Cartesian sections over `U`:

1. **Simplicial-set level section–slice interchange** (`sectionRelSliceIso`,
   `sectionRelSliceIso_forget`): for any `q : Z ⟶ I` and section `u : I ⟶ Z` with
   `hu : u ≫ q = 𝟙 I`, an exact isomorphism of simplicial sets
   `fatOvercategory (SSet.const u₀) ≅ sectionSpace (relSliceProj q u hu) (𝟙 I)`
   intertwining `fatOvercategoryProjection` with postcomposition along `relSliceForget`.
2. **Cartesian fibration and Cartesian edge detection via HTT Lemma 5.2.5.4**
   (`relSliceProj_isCartesianFibration_and_edges`): when `q` is a Cartesian fibration
   and `u` is a Cartesian section of `q`, `relSliceProj q u hu` is a Cartesian fibration
   whose Cartesian edges are precisely those whose `relSliceForget`-image is `q`-Cartesian.
3. **Restriction to Cartesian sections** (`cartesianSectionRelSliceIso`,
   `cartesianSectionRelSliceIso_forget`, `cartesianSectionRelSliceComparison`):
   an exact isomorphism of simplicial sets
   `fatOvercategory (SSet.const U) ≅ cartesianSections (relSliceProj q u hu)`
   commuting strictly with the forgetful projection to `cartesianSections q`, and a
   categorical equivalence from `simplicialOvercategory (SSet.const U)` preserving
   `simplicialOvercategoryProjection (SSet.const U)`.
4. **One-face assembly** (`cartesianSectionOneFaceIso`, `cartesianSectionOneFaceComparison`,
   `shiftedSlice_oneFace_cartesianSections`): transporting along `OneFace.oneFace_iso_of_section`
   identifies `cartesianSections (oneProjection q baseCylinder (lifted q β h))` with
   `fatOvercategory (SSet.const U)` (isomorphically) and `simplicialOvercategory (SSet.const U)`
   (categorically equivalently), strictly over `cartesianSections q`.

The terminal shift orientation follows Keima Akasaka (`@Yonoha`), Hub #4060
comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSlice

open ParametrizedFatUndercategory PointwiseKanExtension

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Simplicial-set level section–slice interchange -/

section SectionSliceInterchange

private abbrev O := SSet.opFunctor.{u}
private abbrev η := SSet.opFunctorCompOpFunctorIso.{u}

private theorem opOp_nat {X Y : SSet.{u}} (f : X ⟶ Y) :
    O.map (O.map f) ≫ (η.app Y).hom = (η.app X).hom ≫ f :=
  η.hom.naturality f

private theorem opProduct_snd (B T : SSet.{u}) :
    (opProduct B T).hom ≫ O.map (snd B T) = snd B.op T.op := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨b, t⟩
  rfl

/-- An isomorphism of maps of simplicial sets induces an isomorphism of their section spaces. -/
private def sectionSpaceIsoOfSquare {E E' S S' : SSet.{u}} (p : E ⟶ S) (p' : E' ⟶ S')
    (eE : E ≅ E') (eS : S ≅ S') (w : p ≫ eS.hom = eE.hom ≫ p') :
    sectionSpace p (𝟙 S) ≅ sectionSpace p' (𝟙 S') := by
  have wInv : p' ≫ eS.inv = eE.inv ≫ p := by
    apply (cancel_mono eS.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, w, Iso.inv_hom_id_assoc]
  let fwd : sectionSpace p (𝟙 S) ⟶ sectionSpace p' (𝟙 S') :=
    (sectionSpaceHomEquiv p' (𝟙 S') (sectionSpace p (𝟙 S))).symm
      ⟨(eS.inv ▷ _) ≫ (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val ≫ eE.hom, by
        rw [Category.assoc, Category.assoc, ← w, ← Category.assoc _ p,
          (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).property, Category.comp_id,
          whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  let bwd : sectionSpace p' (𝟙 S') ⟶ sectionSpace p (𝟙 S) :=
    (sectionSpaceHomEquiv p (𝟙 S) (sectionSpace p' (𝟙 S'))).symm
      ⟨(eS.hom ▷ _) ≫ (sectionSpaceHomEquiv p' (𝟙 S') _ (𝟙 _)).val ≫ eE.inv, by
        rw [Category.assoc, Category.assoc, ← wInv, ← Category.assoc _ p',
          (sectionSpaceHomEquiv p' (𝟙 S') _ (𝟙 _)).property, Category.comp_id,
          whiskerRight_fst_assoc, Iso.hom_inv_id, Category.comp_id]⟩
  have hfwd {T : SSet.{u}} (f : T ⟶ sectionSpace p (𝟙 S)) :
      (sectionSpaceHomEquiv p' (𝟙 S') T (f ≫ fwd)).val =
        (eS.inv ▷ T) ≫ (sectionSpaceHomEquiv p (𝟙 S) T f).val ≫ eE.hom := by
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    have h1 := sectionSpaceHomEquiv_comp_parameter p (𝟙 S) (𝟙 (sectionSpace p (𝟙 S))) f
    rw [Category.comp_id f] at h1
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (S ◁ f), ← h1]
  have hbwd {T : SSet.{u}} (g : T ⟶ sectionSpace p' (𝟙 S')) :
      (sectionSpaceHomEquiv p (𝟙 S) T (g ≫ bwd)).val =
        (eS.hom ▷ T) ≫ (sectionSpaceHomEquiv p' (𝟙 S') T g).val ≫ eE.inv := by
    rw [sectionSpaceHomEquiv_comp_parameter, Equiv.apply_symm_apply]
    have h1 := sectionSpaceHomEquiv_comp_parameter p' (𝟙 S') (𝟙 (sectionSpace p' (𝟙 S'))) g
    rw [Category.comp_id g] at h1
    rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (S' ◁ g), ← h1]
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
    apply Subtype.ext
    rw [hbwd, ← Category.id_comp fwd, hfwd, ← Category.assoc, ← Category.assoc,
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  · apply (sectionSpaceHomEquiv p' (𝟙 S') _).injective
    apply Subtype.ext
    rw [hfwd, ← Category.id_comp bwd, hbwd, ← Category.assoc, ← Category.assoc,
      ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

private theorem sectionSpaceIsoOfSquare_val {E E' S S' T : SSet.{u}} (p : E ⟶ S) (p' : E' ⟶ S')
    (eE : E ≅ E') (eS : S ≅ S') (w : p ≫ eS.hom = eE.hom ≫ p')
    (f : T ⟶ sectionSpace p (𝟙 S)) :
    (sectionSpaceHomEquiv p' (𝟙 S') T (f ≫ (sectionSpaceIsoOfSquare p p' eE eS w).hom)).val =
      (eS.inv ▷ T) ≫ (sectionSpaceHomEquiv p (𝟙 S) T f).val ≫ eE.hom := by
  rw [sectionSpaceHomEquiv_comp_parameter]
  dsimp only [sectionSpaceIsoOfSquare]
  rw [Equiv.apply_symm_apply]
  have h1 := sectionSpaceHomEquiv_comp_parameter p (𝟙 S) (𝟙 (sectionSpace p (𝟙 S))) f
  rw [Category.comp_id f] at h1
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (S ◁ f), ← h1]

private theorem sectionSpaceIsoOfSquare_postcompose {E₁ E₂ E₁' E₂' S S' : SSet.{u}}
    (p₁ : E₁ ⟶ S) (p₂ : E₂ ⟶ S) (g : E₁ ⟶ E₂) (hg : g ≫ p₂ = p₁)
    (p₁' : E₁' ⟶ S') (p₂' : E₂' ⟶ S') (g' : E₁' ⟶ E₂') (hg' : g' ≫ p₂' = p₁')
    (e₁ : E₁ ≅ E₁') (e₂ : E₂ ≅ E₂') (eS : S ≅ S')
    (w₁ : p₁ ≫ eS.hom = e₁.hom ≫ p₁') (w₂ : p₂ ≫ eS.hom = e₂.hom ≫ p₂')
    (hcomm : g ≫ e₂.hom = e₁.hom ≫ g') :
    sectionSpacePostcompose p₁ p₂ g hg (𝟙 S) ≫ (sectionSpaceIsoOfSquare p₂ p₂' e₂ eS w₂).hom =
      (sectionSpaceIsoOfSquare p₁ p₁' e₁ eS w₁).hom ≫
        sectionSpacePostcompose p₁' p₂' g' hg' (𝟙 S') := by
  apply (sectionSpaceHomEquiv p₂' (𝟙 S') _).injective
  apply Subtype.ext
  rw [sectionSpaceIsoOfSquare_val,
    ← Category.id_comp (sectionSpacePostcompose p₁ p₂ g hg (𝟙 S)),
    sectionSpaceHomEquiv_comp_postcompose,
    ← Category.id_comp (sectionSpaceIsoOfSquare p₁ p₁' e₁ eS w₁).hom,
    sectionSpaceHomEquiv_comp_postcompose, sectionSpaceIsoOfSquare_val,
    Category.assoc, Category.assoc, hcomm, Category.assoc]

private def sectionSpaceOpIdIso {E S : SSet.{u}} (p : E ⟶ S) :
    (sectionSpace p (𝟙 S)).op ≅ sectionSpace (O.map p) (𝟙 S.op) :=
  sectionSpaceOpIso p (𝟙 S) ≪≫ eqToIso (congrArg (sectionSpace (O.map p)) (O.map_id S))

private theorem sectionSpaceHomEquiv_eqToIso_base {E S B T : SSet.{u}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (hb : b₁ = b₂) (x : T ⟶ sectionSpace p b₁) :
    (sectionSpaceHomEquiv p b₂ T (x ≫ (eqToIso (congrArg (sectionSpace p) hb)).hom)).val =
      (sectionSpaceHomEquiv p b₁ T x).val := by
  subst hb
  simp

private theorem sectionSpaceOpIdIso_val {E S T : SSet.{u}} (p : E ⟶ S)
    (f : T ⟶ sectionSpace p (𝟙 S)) :
    (sectionSpaceHomEquiv (O.map p) (𝟙 S.op) T.op
      (O.map f ≫ (sectionSpaceOpIdIso p).hom)).val =
      (opProduct S T).hom ≫ O.map (sectionSpaceHomEquiv p (𝟙 S) T f).val := by
  have h1 : O.map f ≫ (sectionSpaceOpIso p (𝟙 S)).hom = sectionOpTests p (𝟙 S) T f :=
    sectionSpaceOpHom_probe p (𝟙 S) f
  have h2 := sectionOpTests_val p (𝟙 S) f
  unfold sectionSpaceOpIdIso
  rw [Iso.trans_hom, ← Category.assoc, sectionSpaceHomEquiv_eqToIso_base (O.map p) (O.map_id S),
    h1]
  exact h2

private theorem sectionSpacePostcompose_eqToIso_base {E E' S B : SSet.{u}}
    (p : E ⟶ S) (p' : E' ⟶ S) (g : E ⟶ E') (hg : g ≫ p' = p)
    {b₁ b₂ : B ⟶ S} (hb : b₁ = b₂) :
    sectionSpacePostcompose p p' g hg b₁ ≫ (eqToIso (congrArg (sectionSpace p') hb)).hom =
      (eqToIso (congrArg (sectionSpace p) hb)).hom ≫ sectionSpacePostcompose p p' g hg b₂ := by
  subst hb
  simp

private theorem sectionSpaceOpIdIso_postcompose {E E' S : SSet.{u}}
    (p : E ⟶ S) (p' : E' ⟶ S) (g : E ⟶ E') (hg : g ≫ p' = p) :
    O.map (sectionSpacePostcompose p p' g hg (𝟙 S)) ≫ (sectionSpaceOpIdIso p').hom =
      (sectionSpaceOpIdIso p).hom ≫
        sectionSpacePostcompose (O.map p) (O.map p') (O.map g)
          (by rw [← O.map_comp, hg]) (𝟙 S.op) := by
  unfold sectionSpaceOpIdIso
  simp only [Iso.trans_hom, ← Category.assoc]
  rw [sectionSpaceOpIso_postcompose p p' g hg (𝟙 S), Category.assoc,
    sectionSpacePostcompose_eqToIso_base (O.map p) (O.map p') (O.map g)
      (by rw [← O.map_comp, hg]) (O.map_id S)]
  simp only [Category.assoc]

private def sectionSpaceOpOpIso {E S : SSet.{u}} (p : E ⟶ S) :
    (sectionSpace (O.map p) (𝟙 S.op)).op ≅ sectionSpace p (𝟙 S) :=
  sectionSpaceOpIdIso (O.map p) ≪≫
    sectionSpaceIsoOfSquare (O.map (O.map p)) p (η.app E) (η.app S) (opOp_nat p)

private theorem sectionSpaceOpIdIso_op_comp {E S : SSet.{u}} (p : E ⟶ S) :
    O.map (sectionSpaceOpIdIso p).hom ≫ (sectionSpaceOpOpIso p).hom =
      (η.app (sectionSpace p (𝟙 S))).hom := by
  let X := sectionSpace p (𝟙 S)
  apply (sectionSpaceHomEquiv p (𝟙 S) X.op.op).injective
  apply Subtype.ext
  unfold sectionSpaceOpOpIso
  rw [Iso.trans_hom, ← Category.assoc, sectionSpaceIsoOfSquare_val, sectionSpaceOpIdIso_val]
  have h1 := sectionSpaceOpIdIso_val p (𝟙 X)
  rw [O.map_id, Category.id_comp] at h1
  rw [h1, O.map_comp, Category.assoc, Category.assoc, opOp_nat]
  let eX : X.op.op ⟶ X := (η.app X).hom
  let eSinv : S ⟶ S.op.op := (η.app S).inv
  have hcomp :
      (eSinv ▷ X.op.op) ≫ (opProduct S.op X.op).hom ≫
        O.map (opProduct S X).hom ≫ (η.app (S ⊗ X)).hom =
      S ◁ eX := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, Category.assoc, Category.assoc,
        ← opOp_nat (fst S X), ← Category.assoc _ (O.map (O.map (fst S X))),
        ← O.map_comp, opProduct_fst, ← Category.assoc _ (O.map (fst S.op X.op)),
        opProduct_fst]
      change (eSinv ▷ X.op.op) ≫ fst S.op.op X.op.op ≫ (η.app S).hom = fst S X.op.op
      rw [whiskerRight_fst_assoc]
      exact (congrArg (fst S X.op.op ≫ ·) (η.app S).inv_hom_id).trans (Category.comp_id _)
    · rw [whiskerLeft_snd, Category.assoc, Category.assoc, Category.assoc,
        ← opOp_nat (snd S X), ← Category.assoc _ (O.map (O.map (snd S X))),
        ← O.map_comp, opProduct_snd, ← Category.assoc _ (O.map (snd S.op X.op)),
        opProduct_snd]
      change (eSinv ▷ X.op.op) ≫ snd S.op.op X.op.op ≫ eX = snd S X.op.op ≫ eX
      rw [whiskerRight_snd_assoc]
  calc (eSinv ▷ X.op.op) ≫ (opProduct S.op X.op).hom ≫
        O.map (opProduct S X).hom ≫ (η.app (S ⊗ X)).hom ≫
          (sectionSpaceHomEquiv p (𝟙 S) X (𝟙 X)).val
      = ((eSinv ▷ X.op.op) ≫ (opProduct S.op X.op).hom ≫
          O.map (opProduct S X).hom ≫ (η.app (S ⊗ X)).hom) ≫
            (sectionSpaceHomEquiv p (𝟙 S) X (𝟙 X)).val := by simp only [Category.assoc]
    _ = (S ◁ eX) ≫ (sectionSpaceHomEquiv p (𝟙 S) X (𝟙 X)).val := by
        rw [hcomp]
    _ = (sectionSpaceHomEquiv p (𝟙 S) X.op.op eX).val := by
        have h2 := sectionSpaceHomEquiv_comp_parameter p (𝟙 S) (𝟙 X) eX
        rw [Category.comp_id eX] at h2
        exact h2.symm

private def pointOpIso : (Δ[0] : SSet.{u}) ≅ (Δ[0] : SSet.{u}).op :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso (stdSimplex.isTerminalObj₀.isTerminalObj O)

private def constPointShapeIso (S : SSet.{u}) :
    Over.mk (𝟙 S) ≅ constantShape (Δ[0] : SSet.{u}) S :=
  Over.isoMk
    { hom := lift (stdSimplex.isTerminalObj₀.from S) (𝟙 S)
      inv := snd (Δ[0] : SSet.{u}) S
      hom_inv_id := lift_snd _ _
      inv_hom_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp }
    (lift_snd _ _)

private theorem sectionSpaceOpIdIso_vertex {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    let u₀ := (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩
    let pOp : (Δ[0] : SSet.{u}) ⟶ sectionSpace (O.map q) (𝟙 I.op) :=
      pointOpIso.hom ≫ O.map (SSet.const u₀) ≫ (sectionSpaceOpIdIso q).hom
    (constPointShapeIso I.op).hom ≫
        (overSectionHomEquiv (Over.mk (O.map q)) (Δ[0] : SSet.{u})).symm pOp =
      dualSectionOf q u hu := by
  intro u₀ pOp
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, constPointShapeIso, Over.isoMk_hom_left, overSectionHomEquiv,
    Equiv.coe_fn_symm_mk, dualSectionOf, Over.homMk_left]
  have hswap : lift (stdSimplex.isTerminalObj₀.from I.op) (𝟙 I.op) ≫ (β_ Δ[0] I.op).hom =
      lift (𝟙 I.op) (stdSimplex.isTerminalObj₀.from I.op) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hswap]
  have hpOp : (sectionSpaceHomEquiv (O.map q) (𝟙 I.op) Δ[0] pOp).val =
      (I.op ◁ pointOpIso.hom) ≫ (opProduct I Δ[0]).hom ≫
        O.map (sectionSpaceHomEquiv q (𝟙 I) Δ[0] (SSet.const u₀)).val := by
    dsimp only [pOp]
    rw [sectionSpaceHomEquiv_comp_parameter, sectionSpaceOpIdIso_val]
  have hu₀ : (sectionSpaceHomEquiv q (𝟙 I) Δ[0] (SSet.const u₀)).val = fst I Δ[0] ≫ u := by
    have hconst : (SSet.const u₀ : Δ[0] ⟶ sectionSpace q (𝟙 I)) = SSet.yonedaEquiv.symm u₀ :=
      (SSet.yonedaEquiv_symm_zero u₀).symm
    rw [hconst]
    have h := congrArg Subtype.val ((strictSectionVertexEquiv q (𝟙 I)).apply_symm_apply ⟨u, hu⟩)
    have h' : lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I) ≫
        (sectionSpaceHomEquiv q (𝟙 I) Δ[0] (SSet.yonedaEquiv.symm u₀)).val = u := h
    have hfst : fst I (Δ[0] : SSet.{u}) ≫ lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I) =
        𝟙 (I ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← h', ← Category.assoc, hfst, Category.id_comp]
  dsimp only [Over.mk_hom]
  erw [hpOp]
  rw [hu₀, O.map_comp, ← Category.assoc _ (O.map (fst I Δ[0])), opProduct_fst,
    ← Category.assoc _ (I.op ◁ pointOpIso.hom), ← Category.assoc _ (fst I.op Δ[0].op),
    Category.assoc (lift _ _), whiskerLeft_fst, lift_fst]
  exact Category.id_comp (O.map u)

private def sectionRelSliceDualIso {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (fatOvercategory (SSet.const ((strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩) :
      Δ[0] ⟶ sectionSpace q (𝟙 I))).op ≅
      sectionSpace (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom (𝟙 I.op) := by
  let u₀ := (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩
  let p₀ : (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 I) := SSet.const u₀
  let pOp : (Δ[0] : SSet.{u}) ⟶ sectionSpace (O.map q) (𝟙 I.op) :=
    pointOpIso.hom ≫ O.map p₀ ≫ (sectionSpaceOpIdIso q).hom
  let e1 : (fatOvercategory p₀).op ≅ fatUndercategory (O.map p₀) :=
    fatOvercategoryOpIso p₀
  let e2 : fatUndercategory (O.map p₀) ≅ fatUndercategory pOp :=
    fatUndercategoryIsoOfDiagramIso (O.map p₀) pointOpIso (sectionSpaceOpIdIso q) rfl
  let e3 : fatUndercategory pOp ≅
      sectionSpace (ParametrizedFatUndercategory.obj
        ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)).hom (𝟙 I.op) :=
    relativeSectionFatUndercategoryIso (Over.mk (O.map q)) pOp
  let eObj : ParametrizedFatUndercategory.obj ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp) ≅
      ParametrizedFatUndercategory.obj (dualSectionOf q u hu) :=
    objIsoOfDiagramIso ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)
      (constPointShapeIso I.op) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using sectionSpaceOpIdIso_vertex q u hu)
  let e4 : sectionSpace (ParametrizedFatUndercategory.obj
        ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)).hom (𝟙 I.op) ≅
      sectionSpace (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom (𝟙 I.op) :=
    sectionSpaceIsoOfSquare _ _ ((Over.forget I.op).mapIso eObj) (Iso.refl I.op) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (Over.w eObj.hom).symm)
  exact e1 ≪≫ e2 ≪≫ e3 ≪≫ e4

private theorem sectionRelSliceDualIso_forget {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (sectionRelSliceDualIso q u hu).hom ≫
      sectionSpacePostcompose (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom (O.map q)
        (ParametrizedFatUndercategory.projection (dualSectionOf q u hu)).left (Over.w _) (𝟙 I.op) =
      O.map (fatOvercategoryProjection
        (SSet.const ((strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩) :
          Δ[0] ⟶ sectionSpace q (𝟙 I))) ≫
        (sectionSpaceOpIdIso q).hom := by
  let u₀ := (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩
  let p₀ : (Δ[0] : SSet.{u}) ⟶ sectionSpace q (𝟙 I) := SSet.const u₀
  let pOp : (Δ[0] : SSet.{u}) ⟶ sectionSpace (O.map q) (𝟙 I.op) :=
    pointOpIso.hom ≫ O.map p₀ ≫ (sectionSpaceOpIdIso q).hom
  let eObj : ParametrizedFatUndercategory.obj ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp) ≅
      ParametrizedFatUndercategory.obj (dualSectionOf q u hu) :=
    objIsoOfDiagramIso ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)
      (constPointShapeIso I.op) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using sectionSpaceOpIdIso_vertex q u hu)
  have h4 : (sectionSpaceIsoOfSquare _ _ ((Over.forget I.op).mapIso eObj) (Iso.refl I.op) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact (Over.w eObj.hom).symm)).hom ≫
      sectionSpacePostcompose (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom (O.map q)
        (ParametrizedFatUndercategory.projection (dualSectionOf q u hu)).left (Over.w _) (𝟙 I.op) =
      sectionSpacePostcompose (ParametrizedFatUndercategory.obj
        ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)).hom
        (O.map q) (ParametrizedFatUndercategory.projection _).left (Over.w _) (𝟙 I.op) := by
    apply (sectionSpaceHomEquiv (O.map q) (𝟙 I.op) _).injective
    apply Subtype.ext
    rw [← Category.id_comp (sectionSpaceIsoOfSquare _ _ _ _ _).hom,
      sectionSpaceHomEquiv_comp_postcompose, sectionSpaceIsoOfSquare_val,
      Iso.refl_inv, id_whiskerRight, Category.id_comp, Category.assoc,
      ← Category.id_comp (sectionSpacePostcompose _ _ _ _ _),
      sectionSpaceHomEquiv_comp_postcompose]
    congr 1
    have hp := congrArg Over.Hom.left (objIsoOfDiagramIso_hom_projection
      ((overSectionHomEquiv (Over.mk (O.map q)) Δ[0]).symm pOp)
      (constPointShapeIso I.op) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using sectionSpaceOpIdIso_vertex q u hu))
    change eObj.hom.left ≫ _ = _
    simpa only [Over.comp_left, Iso.refl_hom, Over.id_left, Category.comp_id] using hp
  unfold sectionRelSliceDualIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [h4]
  erw [relativeSectionFatUndercategoryIso_projection (Over.mk (O.map q)) pOp]
  change (fatOvercategoryOpIso p₀).hom ≫
    fatUndercategoryChange (O.map p₀) pointOpIso.hom (sectionSpaceOpIdIso q).hom rfl ≫
      fatUndercategoryProjection pOp = _
  rw [fatUndercategoryChange_projection, ← Category.assoc, fatOvercategoryOpIso_projection]

/-- **Simplicial-set level section–slice interchange.** For any map `q : Z ⟶ I` and section
`u : I ⟶ Z` (`hu : u ≫ q = 𝟙 I`), the fat overcategory of `sectionSpace q (𝟙 I)` over the
vertex `u₀` representing `u` is isomorphic as a simplicial set to the space of sections of
the relative fat slice `relSliceProj q u hu : relSlice q u hu ⟶ I`. -/
private def sectionRelSliceIso {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    fatOvercategory (SSet.const ((strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩) :
      Δ[0] ⟶ sectionSpace q (𝟙 I)) ≅
      sectionSpace (relSliceProj q u hu) (𝟙 I) :=
  (η.app _).symm ≪≫
    O.mapIso (sectionRelSliceDualIso q u hu) ≪≫
    sectionSpaceOpIdIso (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom ≪≫
    sectionSpaceIsoOfSquare (O.map (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom)
      (relSliceProj q u hu) (Iso.refl _) (η.app I) (by simp [relSliceProj])

/-- The simplicial-set section–slice isomorphism strictly intertwines the forgetful map
`sectionSpacePostcompose _ q (relSliceForget q u hu)` with `fatOvercategoryProjection`. -/
private theorem sectionRelSliceIso_forget {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (sectionRelSliceIso q u hu).hom ≫
      sectionSpacePostcompose (relSliceProj q u hu) q
        (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I) =
      fatOvercategoryProjection
        (SSet.const ((strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩) :
          Δ[0] ⟶ sectionSpace q (𝟙 I)) := by
  let p := (ParametrizedFatUndercategory.obj (dualSectionOf q u hu)).hom
  let pr := (ParametrizedFatUndercategory.projection (dualSectionOf q u hu)).left
  have hprw : pr ≫ O.map q = p := Over.w (ParametrizedFatUndercategory.projection (dualSectionOf q u hu))
  have hsq := sectionSpaceIsoOfSquare_postcompose
    (O.map p) (O.map (O.map q)) (O.map pr) (by rw [← O.map_comp, hprw])
    (relSliceProj q u hu) q (relSliceForget q u hu) (relSliceForget_over q u hu)
    (Iso.refl _) (η.app Z) (η.app I)
    (by simp [relSliceProj, p]) (opOp_nat q)
    (by simp [relSliceForget, pr])
  unfold sectionRelSliceIso
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← hsq, ← Category.assoc (sectionSpaceOpIdIso p).hom,
    ← sectionSpaceOpIdIso_postcompose p (O.map q) pr hprw]
  simp only [Category.assoc]
  rw [← O.map_comp_assoc, sectionRelSliceDualIso_forget, O.map_comp, Category.assoc]
  change (η.app _).inv ≫ O.map (O.map (fatOvercategoryProjection _)) ≫
    O.map (sectionSpaceOpIdIso q).hom ≫ (sectionSpaceOpOpIso q).hom = _
  rw [sectionSpaceOpIdIso_op_comp, opOp_nat, Iso.inv_hom_id_assoc]

end SectionSliceInterchange

/-! ### Section 2: Cartesian fibration and Cartesian edge detection via HTT Lemma 5.2.5.4 -/

section RelSliceCartesian

open ParametrizedFatOvercategory CocartesianParametrizedOvercategories

private def isTerminal_overObj_id {K S : SSet.{u}}
    (p : K ⊗ S ⟶ S) (hp : p ≫ 𝟙 S = snd K S) :
    IsTerminal (overObj (𝟙 S) p) := by
  refine IsTerminal.ofUniqueHom (fun T ↦ (ParametrizedFatOvercategory.homEquiv T.hom (𝟙 S) p hp).symm
    ⟨Over.mkIdTerminal.from _, Over.mkIdTerminal.hom_ext _ _⟩) (fun T a ↦ ?_)
  apply (ParametrizedFatOvercategory.homEquiv T.hom (𝟙 S) p hp).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact Over.mkIdTerminal.hom_ext _ _

private theorem isIso_projection_id {K S : SSet.{u}}
    (p : K ⊗ S ⟶ S) (hp : p ≫ 𝟙 S = snd K S) :
    IsIso (ParametrizedFatOvercategory.projection (𝟙 S) p) := by
  have : IsIso (projectionOver (𝟙 S) p) :=
    isIso_of_isTerminal (isTerminal_overObj_id p hp) Over.mkIdTerminal (projectionOver (𝟙 S) p)
  exact inferInstanceAs (IsIso ((Over.forget S).map (projectionOver (𝟙 S) p)))

private def relSliceOvercategoryIsoOp {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    opOver (overObj q (snd (Δ[0] : SSet.{u}) I ≫ u)) ≅
      ParametrizedFatUndercategory.obj (dualSectionOf q u hu) := by
  let p : (Δ[0] : SSet.{u}) ⊗ I ⟶ Z := snd (Δ[0] : SSet.{u}) I ≫ u
  have hp : p ≫ q = snd (Δ[0] : SSet.{u}) I := by
    dsimp only [p]
    rw [Category.assoc, hu, Category.comp_id]
  let ePtI : Over.mk (𝟙 I.op) ≅ opOver (productOver (Δ[0] : SSet.{u}) I) :=
    Over.isoMk
      { hom := O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I))
        inv := O.map (snd (Δ[0] : SSet.{u}) I)
        hom_inv_id := by
          change O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)) ≫ O.map (snd Δ[0] I) = 𝟙 I.op
          rw [← O.map_comp, lift_snd, O.map_id]
        inv_hom_id := by
          change O.map (snd Δ[0] I) ≫ O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)) =
            𝟙 (O.obj (Δ[0] ⊗ I))
          rw [← O.map_comp]
          have h : snd (Δ[0] : SSet.{u}) I ≫ lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I) = 𝟙 _ := by
            apply CartesianMonoidalCategory.hom_ext
            · exact stdSimplex.isTerminalObj₀.hom_ext _ _
            · simp
          rw [h, O.map_id] }
      (by
        change O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)) ≫ O.map (snd Δ[0] I) = 𝟙 I.op
        rw [← O.map_comp, lift_snd, O.map_id])
  have hdiag : ePtI.hom ≫ opDiagram q p hp = dualSectionOf q u hu := by
    apply Over.OverMorphism.ext
    change O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)) ≫ O.map (snd Δ[0] I ≫ u) = O.map u
    rw [← O.map_comp, ← Category.assoc, lift_snd, Category.id_comp]
  letI : IsIso (oppositeSliceMap q p hp) := oppositeSliceMap_isIso q p hp
  exact asIso (oppositeSliceMap q p hp) ≪≫
    asIso (underChange ePtI.hom (opDiagram q p hp)) ≪≫
    eqToIso (congrArg ParametrizedFatUndercategory.obj hdiag)

private def relSliceOvercategoryIso {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    ParametrizedFatOvercategory.obj q (snd (Δ[0] : SSet.{u}) I ≫ u) ≅ relSlice q u hu :=
  (η.app _).symm ≪≫ O.mapIso ((Over.forget I.op).mapIso (relSliceOvercategoryIsoOp q u hu))

private theorem relSliceOvercategoryIso_proj {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (relSliceOvercategoryIso q u hu).hom ≫ relSliceProj q u hu =
      ParametrizedFatOvercategory.projection q (snd (Δ[0] : SSet.{u}) I ≫ u) ≫ q := by
  unfold relSliceOvercategoryIso relSliceProj
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [← O.map_comp_assoc, Over.w (relSliceOvercategoryIsoOp q u hu).hom]
  change (η.app _).inv ≫ O.map (O.map (ParametrizedFatOvercategory.projection q _ ≫ q)) ≫ (η.app I).hom = _
  rw [opOp_nat, Iso.inv_hom_id_assoc]

private theorem relSliceOvercategoryIsoOp_projection {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (relSliceOvercategoryIsoOp q u hu).hom ≫
        ParametrizedFatUndercategory.projection (dualSectionOf q u hu) =
      (opSlice I).functor.map (projectionOver q (snd (Δ[0] : SSet.{u}) I ≫ u)) := by
  have hproj_eq : ∀ {K Y : Over I.op} {f g : K ⟶ Y} (h : f = g),
      (eqToIso (congrArg ParametrizedFatUndercategory.obj h)).hom ≫
        ParametrizedFatUndercategory.projection g =
      ParametrizedFatUndercategory.projection f := by
    rintro K Y f _ rfl
    simp
  unfold relSliceOvercategoryIsoOp
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [hproj_eq (by
    apply Over.OverMorphism.ext
    change O.map (lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)) ≫
      O.map (snd Δ[0] I ≫ u) = O.map u
    rw [← O.map_comp, ← Category.assoc, lift_snd, Category.id_comp]),
    underChange_projection, oppositeSliceMap_projection]

private theorem relSliceOvercategoryIso_forget {I Z : SSet.{u}} (q : Z ⟶ I)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I) :
    (relSliceOvercategoryIso q u hu).hom ≫ relSliceForget q u hu =
      ParametrizedFatOvercategory.projection q (snd (Δ[0] : SSet.{u}) I ≫ u) := by
  unfold relSliceOvercategoryIso relSliceForget
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [← O.map_comp_assoc]
  have hpr := congrArg Over.Hom.left (relSliceOvercategoryIsoOp_projection q u hu)
  rw [Over.comp_left] at hpr
  rw [hpr]
  change (η.app _).inv ≫ O.map (O.map (ParametrizedFatOvercategory.projection q _)) ≫ (η.app Z).hom = _
  rw [opOp_nat, Iso.inv_hom_id_assoc]

private theorem overcategory_cartesian_of_eq {I Z : SSet.{u}} {r₁ r₂ : Z ⟶ I}
    (hr : r₁ = r₂) (p : (Δ[0] : SSet.{u}) ⊗ I ⟶ Z)
    (hf : IsCartesianFibration (ParametrizedFatOvercategory.projection r₁ p ≫ r₂))
    (he : ∀ a : (Δ[1] : SSet.{u}) ⟶ ParametrizedFatOvercategory.obj r₁ p,
      IsCartesianEdge (ParametrizedFatOvercategory.projection r₁ p ≫ r₂) a ↔
        IsCartesianEdge r₂ (a ≫ ParametrizedFatOvercategory.projection r₁ p)) :
    IsCartesianFibration (ParametrizedFatOvercategory.projection r₂ p ≫ r₂) ∧
      ∀ a : (Δ[1] : SSet.{u}) ⟶ ParametrizedFatOvercategory.obj r₂ p,
        IsCartesianEdge (ParametrizedFatOvercategory.projection r₂ p ≫ r₂) a ↔
          IsCartesianEdge r₂ (a ≫ ParametrizedFatOvercategory.projection r₂ p) := by
  subst hr
  exact ⟨hf, he⟩

/-- **HTT Lemma 5.2.5.4 applied to the relative slice at a Cartesian section.**
If `q : Z ⟶ I` is a Cartesian fibration and `u : I ⟶ Z` is a Cartesian section of `q`,
then `relSliceProj q u hu : relSlice q u hu ⟶ I` is a Cartesian fibration, and an edge
of `relSlice q u hu` is Cartesian if and only if its `relSliceForget`-image in `Z` is
`q`-Cartesian. -/
private theorem relSliceProj_isCartesianFibration_and_edges {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (u : I ⟶ Z) (hu : u ≫ q = 𝟙 I)
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ I, IsCartesianEdge q (e ≫ u)) :
    IsCartesianFibration (relSliceProj q u hu) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ relSlice q u hu,
        IsCartesianEdge (relSliceProj q u hu) e ↔
          IsCartesianEdge q (e ≫ relSliceForget q u hu) := by
  let p : (Δ[0] : SSet.{u}) ⊗ I ⟶ Z := snd (Δ[0] : SSet.{u}) I ≫ u
  have hpCart : IsPointwiseCartesian q p := by
    intro k e
    have hl : lift (SSet.const k) (𝟙 I) ≫ p = u := by
      dsimp only [p]
      rw [← Category.assoc, lift_snd, Category.id_comp]
    rw [hl]
    exact hCart e
  obtain ⟨hFibMap, hEdgeMap⟩ := isCartesianFibration_map hq (𝟙 I) p hpCart
  have hpq : (p ≫ q) ≫ 𝟙 I = snd (Δ[0] : SSet.{u}) I := by
    dsimp only [p]
    rw [Category.comp_id, Category.assoc, hu, Category.comp_id]
  let : IsIso (ParametrizedFatOvercategory.projection (𝟙 I) (p ≫ q)) :=
    isIso_projection_id (p ≫ q) hpq
  let m := ParametrizedFatOvercategory.map q (𝟙 I) p
  let r := ParametrizedFatOvercategory.projection (𝟙 I) (p ≫ q)
  have hmr : m ≫ r = ParametrizedFatOvercategory.projection (q ≫ 𝟙 I) p ≫ q :=
    ParametrizedFatOvercategory.map_projection q (𝟙 I) p
  let : InnerFibration m := hFibMap.innerFibration
  have hFibObj' : IsCartesianFibration (ParametrizedFatOvercategory.projection (q ≫ 𝟙 I) p ≫ q) :=
    hmr ▸ isCartesianFibration_comp hFibMap (isCartesianFibration_of_isIso r)
  have hEdgeObj' (a : (Δ[1] : SSet.{u}) ⟶ ParametrizedFatOvercategory.obj (q ≫ 𝟙 I) p) :
      IsCartesianEdge (ParametrizedFatOvercategory.projection (q ≫ 𝟙 I) p ≫ q) a ↔
        IsCartesianEdge q (a ≫ ParametrizedFatOvercategory.projection (q ≫ 𝟙 I) p) := by
    rw [← hmr]
    exact (⟨isCartesianEdge_of_isCartesianEdge_comp m r a (isCartesianEdge_of_isIso r (a ≫ m)),
      fun h ↦ isCartesianEdge_comp m r a h (isCartesianEdge_of_isIso r (a ≫ m))⟩ :
        IsCartesianEdge (m ≫ r) a ↔ IsCartesianEdge m a).trans (hEdgeMap a)
  obtain ⟨hFibObj, hEdgeObj⟩ := overcategory_cartesian_of_eq (Category.comp_id q) p hFibObj' hEdgeObj'
  let iso := relSliceOvercategoryIso q u hu
  have hproj : iso.inv ≫ (ParametrizedFatOvercategory.projection q p ≫ q) = relSliceProj q u hu := by
    rw [← relSliceOvercategoryIso_proj q u hu, Iso.inv_hom_id_assoc]
  have hforg : iso.inv ≫ ParametrizedFatOvercategory.projection q p = relSliceForget q u hu := by
    rw [← relSliceOvercategoryIso_forget q u hu, Iso.inv_hom_id_assoc]
  constructor
  · rw [← hproj]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso iso.inv) hFibObj
  · intro e
    rw [← hproj]
    change IsCartesianEdge (iso.symm.hom ≫ (ParametrizedFatOvercategory.projection q p ≫ q)) e ↔ _
    rw [isCartesianEdge_sourceIso iso.symm, hEdgeObj]
    change IsCartesianEdge q ((e ≫ iso.inv) ≫ ParametrizedFatOvercategory.projection q p) ↔ _
    rw [Category.assoc, hforg]

end RelSliceCartesian

/-! ### Section 3: Restriction to Cartesian sections -/

section CartesianSectionSlice

private theorem sectionSpacePostcompose_vertex_val {E E' S : SSet.{u}}
    (p : E ⟶ S) (p' : E' ⟶ S) (g : E ⟶ E') (hg : g ≫ p' = p)
    (v : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    (strictSectionVertexEquiv p' (𝟙 S)
      ((sectionSpacePostcompose p p' g hg (𝟙 S)).app (op ⦋0⦌) v)).val =
      (strictSectionVertexEquiv p (𝟙 S) v).val ≫ g := by
  have h1 := strictSectionVertexEquiv_parameter p' (𝟙 S)
    (sectionSpacePostcompose p p' g hg (𝟙 S)) v
  have h2 := strictSectionVertexEquiv_parameter p (𝟙 S) (𝟙 (sectionSpace p (𝟙 S))) v
  rw [sectionSpaceParameterFamily_eq] at h1 h2
  rw [h1, ← Category.id_comp (sectionSpacePostcompose p p' g hg (𝟙 S)),
    sectionSpaceHomEquiv_comp_postcompose, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) h2.symm

private theorem fatOvercategory_range_fullSubcategory {C : SSet.{u}}
    (P : ObjectProperty C.HomotopyCategory)
    (x : (fullSubcategory C P : SSet.{u}) _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ fatOvercategory (SSet.const x.val : Δ[0] ⟶ C))
    (hproj : Subcomplex.range (f ≫ fatOvercategoryProjection (SSet.const x.val)) ≤
      fullSubcategory C P) :
    Subcomplex.range (fatOvercategoryHomEquiv (SSet.const x.val) T f).val ≤
      fullSubcategory C P := by
  apply range_le_fullSubcategory_of_vertices
  intro v
  rcases fatJoin.vertex_cases v with ⟨t, rfl⟩ | ⟨pt, rfl⟩
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fatOvercategoryProjection_homEquiv (SSet.const x.val) f) (op ⦋0⦌)) t
    change P (SSet.HomotopyCategory.mk
      ((fatJoinInl T Δ[0] ≫ (fatOvercategoryHomEquiv (SSet.const x.val) T f).val).app (op ⦋0⦌) t))
    rw [← h]
    exact (mem_fullSubcategory_obj_zero P _).1 (hproj (op ⦋0⦌) ⟨t, rfl⟩)
  · have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app (fatOvercategoryHomEquiv (SSet.const x.val) T f).property (op ⦋0⦌)) pt
    change P (SSet.HomotopyCategory.mk
      ((fatJoinInr T Δ[0] ≫ (fatOvercategoryHomEquiv (SSet.const x.val) T f).val).app (op ⦋0⦌) pt))
    rw [h]
    have hpt : (SSet.const x.val).app (op ⦋0⦌) pt = x.val := by
      have : pt = SSet.stdSimplex.obj₀Equiv.symm 0 := by
        apply SSet.stdSimplex.obj₀Equiv.injective
        exact Fin.eq_zero _
      rw [this]
      exact SSet.yonedaEquiv_const x.val
    rw [hpt]
    exact (mem_fullSubcategory_obj_zero P x.val).1 x.property

/-- The forgetful map on Cartesian sections induced by `relSliceForget q u hu`. -/
private def cartesianSectionsRelSliceForget {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    let u := (strictSectionVertexEquiv q (𝟙 I) U.val).val
    let hu := (strictSectionVertexEquiv q (𝟙 I) U.val).property
    (cartesianSections (relSliceProj q u hu) : SSet.{u}) ⟶ (cartesianSections q : SSet.{u}) := by
  intro u hu
  have hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ I, IsCartesianEdge q (e ≫ u) :=
    (mem_cartesianSections_vertex q U.val).1 U.property
  have hEdge := (relSliceProj_isCartesianFibration_and_edges q hq u hu hCart).2
  refine Subcomplex.lift
    ((cartesianSections (relSliceProj q u hu)).ι ≫
      sectionSpacePostcompose (relSliceProj q u hu) q
        (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I)) ?_
  refine (range_le_cartesianSections_iff q _).2 fun v e ↦ ?_
  have hv := (mem_cartesianSections_vertex (relSliceProj q u hu) v.val).1 v.property e
  rw [hEdge] at hv
  change IsCartesianEdge q
    (e ≫ (strictSectionVertexEquiv q (𝟙 I)
      ((sectionSpacePostcompose _ q (relSliceForget q u hu) _ (𝟙 I)).app (op ⦋0⦌) v.val)).val)
  rw [sectionSpacePostcompose_vertex_val, ← Category.assoc]
  exact hv

@[reassoc]
private theorem cartesianSectionsRelSliceForget_ι {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    let u := (strictSectionVertexEquiv q (𝟙 I) U.val).val
    let hu := (strictSectionVertexEquiv q (𝟙 I) U.val).property
    cartesianSectionsRelSliceForget q hq U ≫ (cartesianSections q).ι =
      (cartesianSections (relSliceProj q u hu)).ι ≫
        sectionSpacePostcompose (relSliceProj q u hu) q
          (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I) :=
  Subcomplex.lift_ι _ _

/-- **Cartesian section–slice isomorphism (HTT 6.3.5.13, p. 626).**
For any Cartesian fibration `q : Z ⟶ I` and any Cartesian section `U` of `q`,
the fat slice `(cartesianSections q)^{/U}` is isomorphic as a simplicial set to
`cartesianSections (relSliceProj q u hu)`. -/
private def cartesianSectionRelSliceIso {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    let u := (strictSectionVertexEquiv q (𝟙 I) U.val).val
    let hu := (strictSectionVertexEquiv q (𝟙 I) U.val).property
    fatOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ (cartesianSections q : SSet.{u})) ≅
      (cartesianSections (relSliceProj q u hu) : SSet.{u}) := by
  intro u hu
  have hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ I, IsCartesianEdge q (e ≫ u) :=
    (mem_cartesianSections_vertex q U.val).1 U.property
  have hEdge := (relSliceProj_isCartesianFibration_and_edges q hq u hu hCart).2
  have huEq : (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩ = U.val :=
    (strictSectionVertexEquiv q (𝟙 I)).symm_apply_apply U.val
  let eAmb : fatOvercategory (SSet.const U.val : Δ[0] ⟶ sectionSpace q (𝟙 I)) ≅
      sectionSpace (relSliceProj q u hu) (𝟙 I) :=
    eqToIso (congrArg (fun v ↦ fatOvercategory (SSet.const v : Δ[0] ⟶ sectionSpace q (𝟙 I)))
      huEq.symm) ≪≫ sectionRelSliceIso q u hu
  have heAmbForget : eAmb.hom ≫
      sectionSpacePostcompose (relSliceProj q u hu) q
        (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I) =
      fatOvercategoryProjection (SSet.const U.val) := by
    have hprojEq : ∀ {v w : (sectionSpace q (𝟙 I)) _⦋0⦌} (h : v = w),
        (eqToIso (congrArg (fun x ↦ fatOvercategory (SSet.const x : Δ[0] ⟶ sectionSpace q (𝟙 I))) h)).hom ≫
          fatOvercategoryProjection (SSet.const w) =
        fatOvercategoryProjection (SSet.const v) := by
      rintro v _ rfl
      simp
    dsimp only [eAmb]
    rw [Iso.trans_hom, Category.assoc, sectionRelSliceIso_forget, hprojEq huEq.symm]
  let incl : fatOvercategory (SSet.const U : Δ[0] ⟶ (cartesianSections q : SSet.{u})) ⟶
      fatOvercategory (SSet.const U.val : Δ[0] ⟶ sectionSpace q (𝟙 I)) :=
    fatOvercategoryChange (SSet.const U) (𝟙 Δ[0]) (cartesianSections q).ι
      (by rw [Category.id_comp]; rfl)
  have hincl_proj : incl ≫ fatOvercategoryProjection (SSet.const U.val) =
      fatOvercategoryProjection (SSet.const U) ≫ (cartesianSections q).ι :=
    fatOvercategoryChange_projection (SSet.const U) (𝟙 Δ[0]) (cartesianSections q).ι _
  have hfwdRange : Subcomplex.range (incl ≫ eAmb.hom) ≤ cartesianSections (relSliceProj q u hu) := by
    refine (range_le_cartesianSections_iff (relSliceProj q u hu) _).2 fun v e ↦ ?_
    rw [hEdge, Category.assoc, ← sectionSpacePostcompose_vertex_val (relSliceProj q u hu) q
      (relSliceForget q u hu) (relSliceForget_over q u hu)]
    have hEq : (sectionSpacePostcompose (relSliceProj q u hu) q
          (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I)).app (op ⦋0⦌)
          ((incl ≫ eAmb.hom).app (op ⦋0⦌) v) =
        ((fatOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v).val := by
      have hc := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (show (incl ≫ eAmb.hom) ≫ sectionSpacePostcompose (relSliceProj q u hu) q
              (relSliceForget q u hu) (relSliceForget_over q u hu) (𝟙 I) =
            fatOvercategoryProjection (SSet.const U) ≫ (cartesianSections q).ι by
              rw [Category.assoc, heAmbForget, hincl_proj]) (op ⦋0⦌)) v
      exact hc
    rw [hEq]
    exact (mem_cartesianSections_vertex q _).1
      ((fatOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v).property e
  let fwd : fatOvercategory (SSet.const U) ⟶ (cartesianSections (relSliceProj q u hu) : SSet.{u}) :=
    Subcomplex.lift (incl ≫ eAmb.hom) hfwdRange
  let bwdAmb : (cartesianSections (relSliceProj q u hu) : SSet.{u}) ⟶
      fatOvercategory (SSet.const U.val) :=
    (cartesianSections (relSliceProj q u hu)).ι ≫ eAmb.inv
  have hbwdProj : bwdAmb ≫ fatOvercategoryProjection (SSet.const U.val) =
      cartesianSectionsRelSliceForget q hq U ≫ (cartesianSections q).ι := by
    dsimp only [bwdAmb]
    rw [Category.assoc, ← heAmbForget, Iso.inv_hom_id_assoc, ← cartesianSectionsRelSliceForget_ι]
  have hbwdRange : Subcomplex.range (fatOvercategoryHomEquiv (SSet.const U.val) _ bwdAmb).val ≤
      cartesianSections q := by
    apply fatOvercategory_range_fullSubcategory (cartesianSectionsProperty q) U bwdAmb
    rw [hbwdProj]
    rintro d _ ⟨x, rfl⟩
    exact ((cartesianSectionsRelSliceForget q hq U).app d x).property
  let bwdLift : fatJoin (cartesianSections (relSliceProj q u hu) : SSet.{u}) Δ[0] ⟶
      (cartesianSections q : SSet.{u}) :=
    Subcomplex.lift (fatOvercategoryHomEquiv (SSet.const U.val) _ bwdAmb).val hbwdRange
  have hbwdInr : fatJoinInr _ Δ[0] ≫ bwdLift = SSet.const U := by
    apply (cancel_mono (cartesianSections q).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    exact (fatOvercategoryHomEquiv (SSet.const U.val) _ bwdAmb).property
  let bwd : (cartesianSections (relSliceProj q u hu) : SSet.{u}) ⟶
      fatOvercategory (SSet.const U) :=
    (fatOvercategoryHomEquiv (SSet.const U) _).symm ⟨bwdLift, hbwdInr⟩
  have hbwd_incl : bwd ≫ incl = bwdAmb := by
    apply (fatOvercategoryHomEquiv (SSet.const U.val) _).injective
    apply Subtype.ext
    rw [fatOvercategoryHomEquiv_change]
    dsimp only [bwd]
    rw [Equiv.apply_symm_apply, fatJoin.map_id, Category.id_comp]
    exact Subcomplex.lift_ι _ hbwdRange
  have hincl_mono : Mono incl := by
    constructor
    intro W f g hfg
    apply (fatOvercategoryHomEquiv (SSet.const U) W).injective
    apply Subtype.ext
    apply (cancel_mono (cartesianSections q).ι).1
    have h1 := congrArg (fun k ↦ (fatOvercategoryHomEquiv (SSet.const U.val) W k).val) hfg
    rw [fatOvercategoryHomEquiv_change, fatOvercategoryHomEquiv_change,
      fatJoin.map_id, Category.id_comp, Category.id_comp] at h1
    exact h1
  refine ⟨fwd, bwd, ?_, ?_⟩
  · apply (cancel_mono incl).1
    rw [Category.assoc, hbwd_incl, Category.id_comp]
    dsimp only [bwdAmb, fwd]
    rw [Subcomplex.lift_ι_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply (cancel_mono (cartesianSections (relSliceProj q u hu)).ι).1
    rw [Category.assoc, Category.id_comp]
    dsimp only [fwd]
    rw [Subcomplex.lift_ι, ← Category.assoc, hbwd_incl]
    dsimp only [bwdAmb]
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The Cartesian section–slice isomorphism strictly intertwines the forgetful projections
to `cartesianSections q`. -/
@[reassoc]
private theorem cartesianSectionRelSliceIso_forget {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    (cartesianSectionRelSliceIso q hq U).hom ≫ cartesianSectionsRelSliceForget q hq U =
      fatOvercategoryProjection (SSet.const U) := by
  let u := (strictSectionVertexEquiv q (𝟙 I) U.val).val
  let hu := (strictSectionVertexEquiv q (𝟙 I) U.val).property
  have huEq : (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩ = U.val :=
    (strictSectionVertexEquiv q (𝟙 I)).symm_apply_apply U.val
  apply (cancel_mono (cartesianSections q).ι).1
  rw [Category.assoc, cartesianSectionsRelSliceForget_ι]
  unfold cartesianSectionRelSliceIso
  dsimp only
  rw [Subcomplex.lift_ι_assoc]
  have hprojEq : ∀ {v w : (sectionSpace q (𝟙 I)) _⦋0⦌} (h : v = w),
      (eqToIso (congrArg (fun x ↦ fatOvercategory (SSet.const x : Δ[0] ⟶ sectionSpace q (𝟙 I))) h)).hom ≫
        fatOvercategoryProjection (SSet.const w) =
      fatOvercategoryProjection (SSet.const v) := by
    rintro v _ rfl
    simp
  rw [Category.assoc, Iso.trans_hom, Category.assoc, sectionRelSliceIso_forget,
    hprojEq huEq.symm, fatOvercategoryChange_projection]

/-- Composing with `fatOvercategoryComparison` gives a categorical equivalence from the strict
slice `simplicialOvercategory (SSet.const U)` to `cartesianSections (relSliceProj q u hu)`
commuting strictly with `simplicialOvercategoryProjection (SSet.const U)`. -/
private def cartesianSectionRelSliceComparison {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    let u := (strictSectionVertexEquiv q (𝟙 I) U.val).val
    let hu := (strictSectionVertexEquiv q (𝟙 I) U.val).property
    simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ (cartesianSections q : SSet.{u})) ⟶
      (cartesianSections (relSliceProj q u hu) : SSet.{u}) :=
  fatOvercategoryComparison (SSet.const U) ≫ (cartesianSectionRelSliceIso q hq U).hom

private theorem cartesianSectionRelSliceComparison_categoricalEquivalence {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    categoricalEquivalences (cartesianSectionRelSliceComparison q hq U) := by
  let : (cartesianSections q : SSet.{u}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_fatOvercategoryComparison (SSet.const U))
    (categoricalEquivalences.of_isIso _)

@[reassoc]
private theorem cartesianSectionRelSliceComparison_forget {I Z : SSet.{u}}
    (q : Z ⟶ I) (hq : IsCartesianFibration q)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌) :
    cartesianSectionRelSliceComparison q hq U ≫ cartesianSectionsRelSliceForget q hq U =
      simplicialOvercategoryProjection (SSet.const U) := by
  unfold cartesianSectionRelSliceComparison
  rw [Category.assoc, cartesianSectionRelSliceIso_forget, fatOvercategoryComparison_projection]

end CartesianSectionSlice

end

end HigherToposTheory.ShiftSlice

/-! ### Section 4: Assembly with `OneFace.lean` and `ShiftClient.lean` -/

namespace HigherToposTheory.ShiftSection

open PointwiseKanExtension BicartesianDualClassification CartesianSectionsTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The forgetful map from Cartesian sections of the one-face to `cartesianSections q`. -/
private def cartesianSectionsOneForget {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) : SSet.{u}) ⟶
      (cartesianSections q : SSet.{u}) :=
  (cartesianSectionsIsoOfIso
    (ShiftSlice.oneProjection q baseCylinder (lifted q β h))
    (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))
    (oneFace_iso_of_section q β h U hU)
    (oneFace_iso_of_section_proj q β h U hU)).hom ≫
    ShiftSlice.cartesianSectionsRelSliceForget q hq U

@[reassoc]
private theorem cartesianSectionsOneForget_ι {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    cartesianSectionsOneForget q hq β h U hU ≫ (cartesianSections q).ι =
      (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h))).ι ≫
        sectionSpacePostcompose
          (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) q
          (ShiftSlice.oneForget q baseCylinder (lifted q β h))
          (ShiftSlice.oneForget_over q baseCylinder (lifted q β h) oneBase) (𝟙 Base) := by
  unfold cartesianSectionsOneForget
  rw [Category.assoc, ShiftSlice.cartesianSectionsRelSliceForget_ι, ← Category.assoc]
  have hι : (cartesianSectionsIsoOfIso
      (ShiftSlice.oneProjection q baseCylinder (lifted q β h))
      (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))
      (oneFace_iso_of_section q β h U hU)
      (oneFace_iso_of_section_proj q β h U hU)).hom ≫
      (cartesianSections (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))).ι =
    (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h))).ι ≫
      sectionSpacePostcompose
        (ShiftSlice.oneProjection q baseCylinder (lifted q β h))
        (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))
        (oneFace_iso_of_section q β h U hU).hom
        (oneFace_iso_of_section_proj q β h U hU) (𝟙 Base) :=
    cartesianSectionsMapOfIso_ι _ _ _ _
  rw [hι, Category.assoc]
  congr 1
  apply (sectionSpaceHomEquiv q (𝟙 Base) _).injective
  apply Subtype.ext
  rw [← Category.id_comp (sectionSpacePostcompose _ _ (oneFace_iso_of_section q β h U hU).hom _ _),
    sectionSpaceHomEquiv_comp_postcompose, sectionSpaceHomEquiv_comp_postcompose,
    ← Category.id_comp (sectionSpacePostcompose _ _ (ShiftSlice.oneForget _ _ _) _ _),
    sectionSpaceHomEquiv_comp_postcompose, Category.assoc,
    oneFace_iso_of_section_forget q β h U hU]

@[reassoc]
private theorem cartesianSectionsOneForget_evaluation {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (s : Base.{u} _⦋0⦌) :
    cartesianSectionsOneForget q hq β h U hU ≫ cartesianSectionsEvaluation q s =
      cartesianSectionsEvaluation (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) s ≫
        ShiftSlice.oneForgetAt q baseCylinder (lifted q β h) oneBase (SSet.const s) := by
  apply pullback.hom_ext
  · simp only [cartesianSectionsEvaluation, Category.assoc, ShiftSlice.oneForgetAt_fst]
    rw [cartesianSectionsOneForget_ι_assoc,
      comp_strictFiberSectionEvaluation_fst_assoc (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) s,
      ← Category.assoc (cartesianSections _).ι,
      comp_strictFiberSectionEvaluation_fst q s, sectionSpaceHomEquiv_comp_postcompose]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Exact simplicial-set isomorphism identifying the fat slice `(cartesianSections q)^{/U}`
with `cartesianSections (oneProjection q baseCylinder (lifted q β h))`, commuting strictly
with the forgetful projection to `cartesianSections q`. -/
private def cartesianSectionOneFaceIso {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    fatOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ (cartesianSections q : SSet.{u})) ≅
      (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) : SSet.{u}) :=
  ShiftSlice.cartesianSectionRelSliceIso q hq U ≪≫
    (cartesianSectionsIsoOfIso
      (ShiftSlice.oneProjection q baseCylinder (lifted q β h))
      (ShiftSlice.relSliceProj q (sectionMap q U) (sectionMap_comp q U))
      (oneFace_iso_of_section q β h U hU)
      (oneFace_iso_of_section_proj q β h U hU)).symm

@[reassoc]
private theorem cartesianSectionOneFaceIso_forget {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    (cartesianSectionOneFaceIso q hq β h U hU).hom ≫
      cartesianSectionsOneForget q hq β h U hU =
      fatOvercategoryProjection (SSet.const U) := by
  unfold cartesianSectionOneFaceIso cartesianSectionsOneForget
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact ShiftSlice.cartesianSectionRelSliceIso_forget q hq U

/-- Categorical equivalence from `simplicialOvercategory (SSet.const U)` to Cartesian sections
of the one-face, commuting strictly with `simplicialOvercategoryProjection (SSet.const U)`. -/
private def cartesianSectionOneFaceComparison {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    simplicialOvercategory (SSet.const U : (Δ[0] : SSet.{u}) ⟶ (cartesianSections q : SSet.{u})) ⟶
      (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) : SSet.{u}) :=
  fatOvercategoryComparison (SSet.const U) ≫ (cartesianSectionOneFaceIso q hq β h U hU).hom

private theorem cartesianSectionOneFaceComparison_categoricalEquivalence {Z : SSet.{u}}
    (q : Z ⟶ Base.{u}) (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    categoricalEquivalences (cartesianSectionOneFaceComparison q hq β h U hU) := by
  let : (cartesianSections q : SSet.{u}).Quasicategory :=
    PresentableSectionLocalization.quasicategory_cartesianSections_of_isCartesianFibration hq
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_fatOvercategoryComparison (SSet.const U))
    (categoricalEquivalences.of_isIso _)

@[reassoc]
private theorem cartesianSectionOneFaceComparison_forget {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    cartesianSectionOneFaceComparison q hq β h U hU ≫
      cartesianSectionsOneForget q hq β h U hU =
      simplicialOvercategoryProjection (SSet.const U) := by
  unfold cartesianSectionOneFaceComparison
  rw [Category.assoc, cartesianSectionOneFaceIso_forget, fatOvercategoryComparison_projection]

@[reassoc]
private theorem cartesianSectionOneFaceComparison_evaluation {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsCartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (s : Base.{u} _⦋0⦌) :
    cartesianSectionOneFaceComparison q hq β h U hU ≫
      cartesianSectionsEvaluation (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) s ≫
        ShiftSlice.oneForgetAt q baseCylinder (lifted q β h) oneBase (SSet.const s) =
      simplicialOvercategoryProjection (SSet.const U) ≫ cartesianSectionsEvaluation q s := by
  rw [← cartesianSectionsOneForget_evaluation q hq β h U hU s,
    cartesianSectionOneFaceComparison_forget_assoc]

private theorem oneProjection_isBicartesian {Z : SSet.{u}} (q : Z ⟶ Base.{u})
    (hq : IsBicartesianFibration q)
    (β : (Δ[1] : SSet.{u}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
    (U : (cartesianSections q : SSet.{u}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U) :
    IsBicartesianFibration (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) := by
  have hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ Base, IsCartesianEdge q (e ≫ sectionMap q U) :=
    (mem_cartesianSections_vertex q U.val).1 U.property
  have hRelCart := (ShiftSlice.relSliceProj_isCartesianFibration_and_edges q hq.1
    (sectionMap q U) (sectionMap_comp q U) hCart).1
  refine ⟨?_, ShiftSlice.oneProjection_cocartesian q baseCylinder (lifted q β h) hq.2⟩
  rw [← oneFace_iso_of_section_proj q β h U hU]
  exact isCartesianFibration_comp (isCartesianFibration_of_isIso _) hRelCart

/-- Combined statement for the shifted section produced by `ShiftClient.shiftedSlice` and
identified on the one-face by `OneFace.lean`: the one-face projection is biCartesian, its
Cartesian sections are strictly isomorphic to `fatOvercategory (SSet.const U)` and
categorically equivalent to `simplicialOvercategory (SSet.const U)`, strictly intertwining
the forgetful projection to `cartesianSections q`. -/
private theorem shiftedSlice_oneFace_cartesianSections
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
      (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U),
      Vertical q β ∧
      IsCocartesianFibration (ShiftSlice.proj q baseCylinder (lifted q β h)) ∧
      (∀ i : Δ[0] ⟶ Base, categoricalEquivalences
        (ShiftSlice.zeroForgetAt q baseCylinder (lifted q β h) shift zeroBase i)) ∧
      IsBicartesianFibration (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) ∧
      (∃ iso : fatOvercategory (SSet.const U : Δ[0] ⟶ (cartesianSections q : SSet.{u + 2})) ≅
          (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) : SSet.{u + 2}),
        iso.hom ≫ cartesianSectionsOneForget q hq.1 β h U hU =
          fatOvercategoryProjection (SSet.const U)) ∧
      (∃ cmp : simplicialOvercategory (SSet.const U : Δ[0] ⟶ (cartesianSections q : SSet.{u + 2})) ⟶
          (cartesianSections (ShiftSlice.oneProjection q baseCylinder (lifted q β h)) : SSet.{u + 2}),
        categoricalEquivalences cmp ∧
        cmp ≫ cartesianSectionsOneForget q hq.1 β h U hU =
          simplicialOvercategoryProjection (SSet.const U)) := by
  obtain ⟨β, h, U, hv, hcocart, hzero, hU⟩ := shiftedSlice X hX q hq one hpoint hBC
  exact ⟨β, h, U, hU, hv, hcocart, hzero,
    oneProjection_isBicartesian q hq β h U hU,
    ⟨cartesianSectionOneFaceIso q hq.1 β h U hU,
      cartesianSectionOneFaceIso_forget q hq.1 β h U hU⟩,
    ⟨cartesianSectionOneFaceComparison q hq.1 β h U hU,
      cartesianSectionOneFaceComparison_categoricalEquivalence q hq.1 β h U hU,
      cartesianSectionOneFaceComparison_forget q hq.1 β h U hU⟩⟩

/-! ### Moving witnesses -/

/-- Moving simplicial-set witness on `I = Δ[1]` with the nonconstant diagonal section
`u : Δ[1] ⟶ Δ[1] ⊗ Δ[1]`: the values at `0` and `1` are distinct, and
`sectionRelSliceIso` strictly intertwines the forgetful map with `fatOvercategoryProjection`. -/
private theorem sectionRelSlice_movingWitness :
    let I : SSet.{u} := Δ[1]
    let Z : SSet.{u} := I ⊗ I
    let q : Z ⟶ I := snd I I
    let u : I ⟶ Z := lift (𝟙 I) (𝟙 I)
    have hu : u ≫ q = 𝟙 I := lift_snd (𝟙 I) (𝟙 I)
    let j₀ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    let j₁ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
    let u₀ := (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩
    j₀ ≫ u ≠ j₁ ≫ u ∧
    ∃ iso : fatOvercategory (SSet.const u₀ : Δ[0] ⟶ sectionSpace q (𝟙 I)) ≅
        sectionSpace (ShiftSlice.relSliceProj q u hu) (𝟙 I),
      iso.hom ≫ sectionSpacePostcompose (ShiftSlice.relSliceProj q u hu) q
        (ShiftSlice.relSliceForget q u hu) (ShiftSlice.relSliceForget_over q u hu) (𝟙 I) =
        fatOvercategoryProjection (SSet.const u₀) := by
  intro I Z q u hu j₀ j₁ u₀
  refine ⟨?_, ShiftSlice.sectionRelSliceIso q u hu, ShiftSlice.sectionRelSliceIso_forget q u hu⟩
  intro heq
  have h01 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Z ↦
    SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (f ≫ fst I I))) heq
  rw [Category.assoc, Category.assoc] at h01
  change SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (j₀ ≫ lift (𝟙 I) (𝟙 I) ≫ fst I I)) =
    SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv (j₁ ≫ lift (𝟙 I) (𝟙 I) ≫ fst I I)) at h01
  rw [lift_fst, Category.comp_id, Category.comp_id] at h01
  change SSet.stdSimplex.obj₀Equiv.{u} (SSet.yonedaEquiv (SSet.const.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm 0))) =
    SSet.stdSimplex.obj₀Equiv.{u} (SSet.yonedaEquiv (SSet.const.{u} (SSet.stdSimplex.obj₀Equiv.{u}.symm 1))) at h01
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h01
  exact absurd h01 (by decide)

/-- Moving Cartesian-section witness on `I = Δ[1]`, `Z = coherentIso ⊗ Δ[1]`, `q = snd`,
with the nonconstant Cartesian section `u = lift (yonedaEquiv.symm coherentIso.hom.edge) (𝟙 Δ[1])`:
its values at `0` and `1` are `coherentIso.x₀ ≠ coherentIso.x₁`, it defines a genuine Cartesian
section `U`, `relSliceProj q u hu` is a Cartesian fibration whose Cartesian edges are detected by
`relSliceForget`, and `cartesianSectionRelSliceIso` / `cartesianSectionRelSliceComparison`
identify the fat/strict slices over `U` with `cartesianSections (relSliceProj q u hu)` strictly
over `cartesianSections q`. -/
private theorem cartesianSectionRelSlice_movingWitness :
    let I : SSet.{u} := Δ[1]
    let Z : SSet.{u} := coherentIso.{u} ⊗ I
    let q : Z ⟶ I := snd coherentIso.{u} I
    let fwd : I ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
    let u : I ⟶ Z := lift fwd (𝟙 I)
    let j₀ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
    let j₁ : (Δ[0] : SSet.{u}) ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)
    ∃ (hq : IsCartesianFibration q) (U : (cartesianSections q : SSet.{u}) _⦋0⦌),
      (strictSectionVertexEquiv q (𝟙 I) U.val).val = u ∧
      j₀ ≫ u ≠ j₁ ≫ u ∧
      IsCartesianFibration (ShiftSlice.relSliceProj q
        (strictSectionVertexEquiv q (𝟙 I) U.val).val
        (strictSectionVertexEquiv q (𝟙 I) U.val).property) ∧
      (∃ iso : fatOvercategory (SSet.const U : Δ[0] ⟶ (cartesianSections q : SSet.{u})) ≅
          (cartesianSections (ShiftSlice.relSliceProj q
            (strictSectionVertexEquiv q (𝟙 I) U.val).val
            (strictSectionVertexEquiv q (𝟙 I) U.val).property) : SSet.{u}),
        iso.hom ≫ ShiftSlice.cartesianSectionsRelSliceForget q hq U =
          fatOvercategoryProjection (SSet.const U)) ∧
      (∃ cmp : simplicialOvercategory (SSet.const U : Δ[0] ⟶ (cartesianSections q : SSet.{u})) ⟶
          (cartesianSections (ShiftSlice.relSliceProj q
            (strictSectionVertexEquiv q (𝟙 I) U.val).val
            (strictSectionVertexEquiv q (𝟙 I) U.val).property) : SSet.{u}),
        categoricalEquivalences cmp ∧
        cmp ≫ ShiftSlice.cartesianSectionsRelSliceForget q hq U =
          simplicialOvercategoryProjection (SSet.const U)) := by
  intro I Z q fwd u j₀ j₁
  have hu : u ≫ q = 𝟙 I := lift_snd fwd (𝟙 I)
  have hq : IsCartesianFibration q :=
    ParametrizedFatUndercategory.isCartesianFibration_productSnd coherentIso.{u} I
  have hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ I, IsCartesianEdge q (e ≫ u) := by
    intro e
    apply (ParametrizedFatUndercategory.isCartesianEdge_productSnd_iff (e ≫ u)).2
    let : (coherentIso.{u}).KanComplex :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _
          coherentIso.rlp_terminal_from)
    exact (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{u})).all_isIso _
  let u₀ : (sectionSpace q (𝟙 I)) _⦋0⦌ := (strictSectionVertexEquiv q (𝟙 I)).symm ⟨u, hu⟩
  have hu₀ : (strictSectionVertexEquiv q (𝟙 I) u₀).val = u :=
    congrArg Subtype.val ((strictSectionVertexEquiv q (𝟙 I)).apply_symm_apply ⟨u, hu⟩)
  have huMem : u₀ ∈ (cartesianSections q).obj (op ⦋0⦌) :=
    (mem_cartesianSections_vertex q u₀).2 (fun e ↦ hu₀.symm ▸ hCart e)
  let U : (cartesianSections q : SSet.{u}) _⦋0⦌ := ⟨u₀, huMem⟩
  have hne : j₀ ≫ u ≠ j₁ ≫ u := by
    intro heq
    have h01 := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Z ↦ SSet.yonedaEquiv (f ≫ fst coherentIso.{u} I)) heq
    rw [Category.assoc, Category.assoc] at h01
    change SSet.yonedaEquiv (j₀ ≫ lift fwd (𝟙 I) ≫ fst coherentIso.{u} I) =
      SSet.yonedaEquiv (j₁ ≫ lift fwd (𝟙 I) ≫ fst coherentIso.{u} I) at h01
    rw [lift_fst] at h01
    have h0 : SSet.yonedaEquiv (j₀ ≫ fwd) = coherentIso.x₀ := by
      have hj₀ : j₀ = SSet.stdSimplex.δ (1 : Fin 2) := (SSet.stdSimplex.δ_one_eq_const).symm
      rw [hj₀, show fwd = SSet.yonedaEquiv.symm coherentIso.hom.edge from rfl,
        coherentIso.hom.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply]
    have h1 : SSet.yonedaEquiv (j₁ ≫ fwd) = coherentIso.x₁ := by
      have hj₁ : j₁ = SSet.stdSimplex.δ (0 : Fin 2) := (SSet.stdSimplex.δ_zero_eq_const).symm
      rw [hj₁, show fwd = SSet.yonedaEquiv.symm coherentIso.hom.edge from rfl,
        coherentIso.hom.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply]
    rw [h0, h1] at h01
    exact coherentIso_x₀_ne_x₁ h01
  refine ⟨hq, U, hu₀, hne,
    (ShiftSlice.relSliceProj_isCartesianFibration_and_edges q hq
      (strictSectionVertexEquiv q (𝟙 I) U.val).val
      (strictSectionVertexEquiv q (𝟙 I) U.val).property
      ((mem_cartesianSections_vertex q U.val).1 U.property)).1,
    ⟨ShiftSlice.cartesianSectionRelSliceIso q hq U,
      ShiftSlice.cartesianSectionRelSliceIso_forget q hq U⟩,
    ⟨ShiftSlice.cartesianSectionRelSliceComparison q hq U,
      ShiftSlice.cartesianSectionRelSliceComparison_categoricalEquivalence q hq U,
      ShiftSlice.cartesianSectionRelSliceComparison_forget q hq U⟩⟩

end

end HigherToposTheory.ShiftSection
