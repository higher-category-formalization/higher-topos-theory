module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import all LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Limits of spaces and native left fibrations

[HTT Corollary 3.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=234)
(April 2017, printed p. 216). As in the native colimit criterion, the
working universe `max u v` contains the original shape and total space,
and the classifier of spaces lives one universe higher. The comparison
uses families of actual sections and commutes with the base inclusions.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev L : SSet.{u} ⥤ SSet.{max u v} := SSet.uliftFunctor.{v, u}

private def liftTensorIso {A D : SSet.{u}} {A' D' : SSet.{max u v}}
    (a : L.obj A ≅ A') (d : L.obj D ≅ D') : L.obj (A ⊗ D) ≅ A' ⊗ D' :=
  (Functor.Monoidal.μIso L A D).symm ≪≫ (a ⊗ᵢ d)

private theorem liftTensorIso_inv_naturality {A B D F : SSet.{u}}
    {A' B' D' F' : SSet.{max u v}}
    (a : L.obj A ≅ A') (b : L.obj B ≅ B') (d : L.obj D ≅ D') (e : L.obj F ≅ F')
    {f : A ⟶ B} {f' : A' ⟶ B'} {g : D ⟶ F} {g' : D' ⟶ F'}
    (hf : L.map f ≫ b.hom = a.hom ≫ f') (hg : L.map g ≫ e.hom = d.hom ≫ g') :
    (f' ⊗ₘ g') ≫ (liftTensorIso b e).inv = (liftTensorIso a d).inv ≫ L.map (f ⊗ₘ g) := by
  apply (cancel_mono (liftTensorIso b e).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_epi (liftTensorIso a d).hom).1
  simp only [Iso.hom_inv_id_assoc]
  change (Functor.OplaxMonoidal.δ L A D ≫ (a.hom ⊗ₘ d.hom)) ≫ (f' ⊗ₘ g') =
    L.map (f ⊗ₘ g) ≫ Functor.OplaxMonoidal.δ L B F ≫ (b.hom ⊗ₘ e.hom)
  rw [Category.assoc, tensorHom_comp_tensorHom, ← hf, ← hg, ← tensorHom_comp_tensorHom,
    ← Category.assoc, Functor.OplaxMonoidal.δ_natural, Category.assoc]

private def sectionFamilyLiftEquiv {B X Y : SSet.{u}} {B' Y' : SSet.{max u v}}
    (p : X ⟶ Y) (g : B ⟶ Y) (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (g' : B' ⟶ Y') (h : L.map g ≫ y.hom = b.hom ≫ g') (n : SimplexCategory) :
    { f : B ⊗ stdSimplex.obj n ⟶ X // f ≫ p = CartesianMonoidalCategory.fst _ _ ≫ g } ≃
    { f : B' ⊗ stdSimplex.obj n ⟶ L.obj X //
        f ≫ (L.map p ≫ y.hom) = CartesianMonoidalCategory.fst _ _ ≫ g' } := by
  let d := uliftStdIso.{u, v} n
  let e := liftTensorIso b d
  let ff := fullyFaithfulSSetULift.{u, v}
  refine Equiv.subtypeEquiv (ff.homEquiv.trans (e.homCongr (Iso.refl _))) (fun f ↦ ?_)
  change f ≫ p = CartesianMonoidalCategory.fst _ _ ≫ g ↔
    (e.inv ≫ L.map f ≫ 𝟙 _) ≫ (L.map p ≫ y.hom) = CartesianMonoidalCategory.fst _ _ ≫ g'
  have base : e.hom ≫ CartesianMonoidalCategory.fst _ _ ≫ g' =
      L.map (CartesianMonoidalCategory.fst _ _ ≫ g) ≫ y.hom := by
    change (Functor.OplaxMonoidal.δ L _ _ ≫ (b.hom ⊗ₘ d.hom)) ≫ _ = _
    simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst_assoc, ← h,
      Functor.OplaxMonoidal.δ_fst_assoc, Functor.map_comp]
  rw [Category.comp_id, Category.assoc, e.inv_comp_eq, base, ← L.map_comp_assoc,
    cancel_mono]
  exact ⟨L.congr_map, ff.map_injective⟩

private def sectionSimplexLiftEquiv {B X Y : SSet.{u}} {B' Y' : SSet.{max u v}}
    (p : X ⟶ Y) (g : B ⟶ Y) (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (g' : B' ⟶ Y') (h : L.map g ≫ y.hom = b.hom ≫ g') (n : SimplexCategory) :
    (stdSimplex.obj n ⟶ sectionSpace p g) ≃
      (stdSimplex.obj n ⟶ sectionSpace (L.map p ≫ y.hom) g') :=
  (sectionSpaceHomEquiv p g _).trans
    ((sectionFamilyLiftEquiv p g b y g' h n).trans (sectionSpaceHomEquiv _ _ _).symm)

private theorem sectionSimplexLiftEquiv_val {B X Y : SSet.{u}} {B' Y' : SSet.{max u v}}
    (p : X ⟶ Y) (g : B ⟶ Y) (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (g' : B' ⟶ Y') (h : L.map g ≫ y.hom = b.hom ≫ g') (n : SimplexCategory)
    (s : stdSimplex.obj n ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv _ _ _ (sectionSimplexLiftEquiv.{u, v} p g b y g' h n s)).val =
      (liftTensorIso b (uliftStdIso n)).inv ≫ L.map (sectionSpaceHomEquiv p g _ s).val := by
  simp only [sectionSimplexLiftEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  show (liftTensorIso b (uliftStdIso n)).inv ≫ L.map (sectionSpaceHomEquiv p g _ s).val ≫ 𝟙 _ = _
  rw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The lift of a section space is the space of sections of the lifted
projection, with the shape and base identified by the supplied isomorphisms. -/
private def uliftSectionSpaceIso {B X Y : SSet.{u}} {B' Y' : SSet.{max u v}}
    (p : X ⟶ Y) (g : B ⟶ Y) (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (g' : B' ⟶ Y') (h : L.map g ≫ y.hom = b.hom ≫ g') :
    L.obj (sectionSpace p g) ≅ sectionSpace (L.map p ≫ y.hom) g' := by
  let simplex (n : SimplexCategory) :=
    sectionSimplexLiftEquiv.{u, v} p g b y g' h n
  let component (n : SimplexCategoryᵒᵖ) :=
    (Equiv.ulift.trans (SSet.yonedaEquiv.symm.trans
      ((simplex n.unop).trans SSet.yonedaEquiv))).toIso
  refine NatIso.ofComponents component ?_
  intro n m f
  apply ConcreteCategory.hom_ext
  change ∀ s : ULift.{v} ((sectionSpace p g).obj n), _
  rintro ⟨s⟩
  change SSet.yonedaEquiv (simplex m.unop (SSet.yonedaEquiv.symm ((sectionSpace p g).map f.unop.op s))) =
    (sectionSpace _ _).map f.unop.op (SSet.yonedaEquiv (simplex n.unop (SSet.yonedaEquiv.symm s)))
  rw [← SSet.yonedaEquiv_symm_naturality_left f.unop, SSet.yonedaEquiv_naturality f.unop]
  refine congrArg (SSet.yonedaEquiv (X := sectionSpace (L.map p ≫ y.hom) g') (n := m.unop)) ?_
  apply (sectionSpaceHomEquiv (L.map p ≫ y.hom) g' (stdSimplex.obj m.unop)).injective
  apply Subtype.ext
  simp only [simplex, sectionSimplexLiftEquiv_val, sectionSpaceHomEquiv_comp_parameter]
  rw [← id_tensorHom, ← id_tensorHom, Functor.map_comp, ← Category.assoc,
    ← liftTensorIso_inv_naturality b b (uliftStdIso m.unop) (uliftStdIso n.unop)
      (f := 𝟙 B) (f' := 𝟙 B') (g := stdSimplex.map f.unop) (g' := stdSimplex.map f.unop)
      (by simp) (by rfl), Category.assoc]

private theorem uliftSectionSpaceIso_hom_app {B X Y : SSet.{u}} {B' Y' : SSet.{max u v}}
    (p : X ⟶ Y) (g : B ⟶ Y) (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (g' : B' ⟶ Y') (h : L.map g ≫ y.hom = b.hom ≫ g') (n : SimplexCategoryᵒᵖ)
    (s : (sectionSpace p g).obj n) :
    (uliftSectionSpaceIso.{u, v} p g b y g' h).hom.app n (ULift.up s) =
      SSet.yonedaEquiv (sectionSimplexLiftEquiv.{u, v} p g b y g' h n.unop (SSet.yonedaEquiv.symm s)) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftSectionSpaceIso_restriction {A B X Y : SSet.{u}}
    {A' B' Y' : SSet.{max u v}} (i : A ⟶ B) (p : X ⟶ Y) (g : B ⟶ Y)
    (a : L.obj A ≅ A') (b : L.obj B ≅ B') (y : L.obj Y ≅ Y')
    (i' : A' ⟶ B') (g' : B' ⟶ Y')
    (hi : L.map i ≫ b.hom = a.hom ≫ i') (hg : L.map g ≫ y.hom = b.hom ≫ g') :
    L.map (sectionSpaceRestriction i p g) ≫
        (uliftSectionSpaceIso.{u, v} p (i ≫ g) a y (i' ≫ g') (by
          rw [L.map_comp, Category.assoc, hg, ← Category.assoc, hi, Category.assoc])).hom =
      (uliftSectionSpaceIso.{u, v} p g b y g' hg).hom ≫ sectionSpaceRestriction i' (L.map p ≫ y.hom) g' := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  change ∀ s : ULift.{v} ((sectionSpace p g).obj n), _
  rintro ⟨s⟩
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  have hs : (L.{u, v}.map (sectionSpaceRestriction i p g)).app n (ULift.up s) =
      ULift.up ((sectionSpaceRestriction i p g).app n s) := rfl
  rw [hs, uliftSectionSpaceIso_hom_app, uliftSectionSpaceIso_hom_app]
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg (SSet.yonedaEquiv (X := sectionSpace (L.map p ≫ y.hom) (i' ≫ g')) (n := n.unop)) ?_
  apply (sectionSpaceHomEquiv (L.map p ≫ y.hom) (i' ≫ g') (stdSimplex.obj n.unop)).injective
  apply Subtype.ext
  simp only [sectionSimplexLiftEquiv_val, sectionSpaceHomEquiv_comp_restriction]
  rw [← tensorHom_id, ← tensorHom_id, Functor.map_comp, ← Category.assoc,
    ← liftTensorIso_inv_naturality a b (uliftStdIso n.unop) (uliftStdIso n.unop)
      hi (g := 𝟙 _) (g' := 𝟙 _) (by simp), Category.assoc]

private def liftLeftConeIso (K : SSet.{u}) :
    L.{u, v}.obj (simplicialLeftCone K) ≅ simplicialLeftCone (L.{u, v}.obj K) :=
  uliftStdJoinIso.{u, v} ⦋0⦌ K

private theorem liftLeftConeIso_inclusion (K : SSet.{u}) :
    L.{u, v}.map (simplicialLeftConeDiagram.app K) ≫ (liftLeftConeIso.{u, v} K).hom =
      simplicialLeftConeDiagram.app (L.{u, v}.obj K) :=
  uliftStdJoinIso_inr.{u, v} ⦋0⦌ K

/-- Lift the original projection and identify its base with the left cone
on the lifted indexing simplicial set. -/
def uliftLeftConeProjection {K E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) :
    (SSet.uliftFunctor.{v, u}).obj E ⟶
      simplicialLeftCone ((SSet.uliftFunctor.{v, u}).obj K) := by
  exact (SSet.uliftFunctor.{v, u}).map p ≫ (liftLeftConeIso.{u, v} K).hom

set_option backward.isDefEq.respectTransparency false in
/-- The lifted projection over the lifted left cone is a left fibration. -/
theorem leftFibrations_uliftLeftConeProjection {K E : SSet.{u}}
    (p : E ⟶ simplicialLeftCone K) (hp : leftFibrations p) :
    leftFibrations (uliftLeftConeProjection.{u, v} p) := by
  unfold uliftLeftConeProjection
  refine leftFibrations.comp_mem _ _ ?_ (leftFibrations.of_isIso _)
  apply (leftFibrations_iff_op_rightFibrations _).2
  change rightFibrations (L.{u, v}.map (SSet.opFunctor.map p))
  exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations p).1 hp)

/-- The lift of the space of cone sections identifies with the cone sections
of the lifted projection. -/
def uliftLeftConeSectionsIso {K E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) :
    (SSet.uliftFunctor.{v, u}).obj (sectionSpace p (𝟙 (simplicialLeftCone K))) ≅
      sectionSpace (uliftLeftConeProjection.{u, v} p) (𝟙 _) :=
  uliftSectionSpaceIso.{u, v} p (𝟙 _) (liftLeftConeIso.{u, v} K) (liftLeftConeIso.{u, v} K)
    (𝟙 _) (by simp)

/-- The lift of the space of base sections identifies with the base sections
of the lifted projection. -/
def uliftLeftConeBaseSectionsIso {K E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) :
    (SSet.uliftFunctor.{v, u}).obj (sectionSpace p (simplicialLeftConeDiagram.app K ≫ 𝟙 _)) ≅
      sectionSpace (uliftLeftConeProjection.{u, v} p)
        (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K) ≫ 𝟙 _) :=
  uliftSectionSpaceIso.{u, v} p _ (Iso.refl _) (liftLeftConeIso.{u, v} K) _
    (by
      simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
        liftLeftConeIso_inclusion.{u, v} K)

/-- The section comparison square uses the original cone inclusion and the
cone inclusion on the lifted index. -/
@[reassoc]
theorem uliftLeftConeSectionsIso_restriction {K E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) :
    (SSet.uliftFunctor.{v, u}).map (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) ≫
        (uliftLeftConeBaseSectionsIso.{u, v} p).hom =
      (uliftLeftConeSectionsIso.{u, v} p).hom ≫
        sectionSpaceRestriction
          (simplicialLeftConeDiagram.app ((SSet.uliftFunctor.{v, u}).obj K))
          (uliftLeftConeProjection.{u, v} p) (𝟙 _) :=
  uliftSectionSpaceIso_restriction.{u, v} _ p (𝟙 _) (Iso.refl _) (liftLeftConeIso.{u, v} K)
    (liftLeftConeIso.{u, v} K) _ (𝟙 _)
    (by simpa only [Iso.refl_hom, Category.id_comp] using liftLeftConeIso_inclusion.{u, v} K) (by simp)

private theorem geometric_iff_homotopyInverse {A B : SSet.{u}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ B) : simplicialGeometricWeakEquivalences f ↔ HasSimplicialHomotopyInverse f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).trans
    (isIso_toKanHomotopyCategory_map_iff_of_kan f)

/-- The literal section restriction over the original left fibration
is a homotopy equivalence exactly when its ambient counterpart is. -/
theorem hasSimplicialHomotopyInverse_uliftLeftConeSectionRestriction_iff
    {K E : SSet.{u}} (p : E ⟶ simplicialLeftCone K) (hp : leftFibrations p) :
    HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app (SSet.uliftFunctor.{v, u}.obj K))
        (uliftLeftConeProjection.{u, v} p) (𝟙 _)) ↔
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) := by
  let r := sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)
  let q := uliftLeftConeProjection.{u, v} p
  let i := simplicialLeftConeDiagram.app (L.{u, v}.obj K)
  let r' := sectionSpaceRestriction i q (𝟙 _)
  have hq := leftFibrations_uliftLeftConeProjection.{u, v} p hp
  let : (sectionSpace p (𝟙 _)).KanComplex := kanComplex_sectionSpace_left hp _
  let : (sectionSpace p (simplicialLeftConeDiagram.app K ≫ 𝟙 _)).KanComplex :=
    kanComplex_sectionSpace_left hp _
  let : (sectionSpace q (𝟙 _)).KanComplex := kanComplex_sectionSpace_left hq _
  let : (sectionSpace q (i ≫ 𝟙 _)).KanComplex := kanComplex_sectionSpace_left hq _
  change HasSimplicialHomotopyInverse r' ↔ HasSimplicialHomotopyInverse r
  rw [← geometric_iff_homotopyInverse r', ← geometric_iff_homotopyInverse r,
    ← simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{u, v} r,
    ← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (L.map r)
      (uliftLeftConeBaseSectionsIso.{u, v} p).hom]
  change simplicialGeometricWeakEquivalences r' ↔
    simplicialGeometricWeakEquivalences
      (L.map (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) ≫ _)
  rw [uliftLeftConeSectionsIso_restriction,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]

/-- HTT Corollary 3.3.3.3 in a working universe containing the original
index and total space. The classification zigzag lives over the left
cone in the classifier universe. The section test uses the restriction
along the original inclusion of the index into its left cone. -/
theorem isLimitDiagram_iff_classifiedSectionRestriction_native {K E : SSet.{u}}
    (q : simplicialLeftCone ((SSet.uliftFunctor.{max u v + 1, u}).obj K) ⟶ spaces.{max u v})
    (p : E ⟶ simplicialLeftCone K) (hp : leftFibrations p)
    (classified : LeftFibrationCovariantZigzag
      (Over.mk (uliftLeftConeProjection.{u, max u v + 1} p))
      (Over.mk (pullback.snd pointedSpacesProjection q))) :
    IsLimitDiagram q ↔ HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialLeftConeDiagram.app K) p (𝟙 _)) :=
  (isLimitDiagram_iff_classifiedSectionRestriction q _ classified).trans
    (hasSimplicialHomotopyInverse_uliftLeftConeSectionRestriction_iff p hp)

end

end HigherToposTheory
