module

public import HigherToposTheory.Chapter1.ReedySieveColimitComparison
public import HigherToposTheory.Chapter1.ReedySimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Functor.KanExtension.RestrictedYoneda

/-!
# Boundary realization and cosimplicial latching maps

For the frame test in the presentation step of HTT A.3.6.15 we use the
actual right slice of Notation A.2.9.7. Its colimit on standard simplices
is the boundary: in every degree each nonsurjection has a smallest face,
its image. This also computes the empty latching object in degree zero.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet Opposite
open scoped Simplicial

universe u v w

namespace HigherToposTheory.WeakExponentialLimit.Dugger

open ReedyCategory

noncomputable section

local notation "faces" n => simplexReedyCategory.latchingObjects ⦋n⦌

variable {n : ℕ}

private theorem notEpi (a : (faces n).FullSubcategory) : ¬ Epi a.obj.hom.hom := by
  intro h
  have hmono : Mono a.obj.hom.hom := a.obj.hom.property
  have he := le_antisymm (SimplexCategory.reedyStructure.le₂ a.obj.hom.hom hmono)
    (SimplexCategory.reedyStructure.le₁ a.obj.hom.hom h)
  have hn : a.obj.left.obj ≠ ⦋n⦌ := a.property
  exact hn (SimplexCategory.ext he)

/-- Every proper injection gives a simplex of the boundary. -/
def faceLeg (a : (faces n).FullSubcategory) :
    stdSimplex.{u}.obj a.obj.left.obj ⟶ (boundary n : SSet) :=
  Subcomplex.lift (stdSimplex.map a.obj.hom.hom) (by
    rintro k _ ⟨x, rfl⟩ hs
    have : Epi (stdSimplex.objEquiv x ≫ a.obj.hom.hom) :=
      SimplexCategory.epi_iff_surjective.2 hs
    exact notEpi a (epi_of_epi_fac (f := stdSimplex.objEquiv x) rfl))

theorem faceLeg_ι (a : (faces n).FullSubcategory) :
    faceLeg.{u} a ≫ (boundary n).ι = stdSimplex.map a.obj.hom.hom := by rfl

/-- The boundary as a cocone on the right Reedy slice. -/
def boundaryCocone (n : ℕ) : Cocone (rightSieveDiagram stdSimplex.{u} (faces n)) where
  pt := (boundary n : SSet)
  ι :=
    { app := faceLeg
      naturality := by
        intro a b g
        apply (cancel_mono (boundary n).ι).1
        change (stdSimplex.map g.hom.left.hom ≫ faceLeg b) ≫ _ = (faceLeg a ≫ 𝟙 _) ≫ _
        rw [Category.assoc, Category.comp_id, faceLeg_ι, faceLeg_ι,
          ← Functor.map_comp]
        exact congrArg (fun t ↦ stdSimplex.map t.hom) (Over.w g.hom) }

variable {k : SimplexCategoryᵒᵖ}

private def imageFace (x : (boundary.{u} n : SSet).obj k) : (faces n).FullSubcategory :=
  let f := stdSimplex.objEquiv x.val
  ⟨Over.mk (Y := ⟨image f⟩) ⟨image.ι f, show Mono (image.ι f) by infer_instance⟩, by
    change image f ≠ ⦋n⦌
    intro h
    have ep : Epi (image.ι f) := by
      have aux {m : SimplexCategory} (i : m ⟶ ⦋n⦌) [Mono i] (e : m = ⦋n⦌) : Epi i := by
        subst m
        exact SimplexCategory.epi_iff_surjective.2
          (Finite.injective_iff_surjective.1 (SimplexCategory.mono_iff_injective.1 inferInstance))
      exact aux _ h
    have ef : Epi f := image.fac f ▸ (inferInstance : Epi (factorThruImage f ≫ image.ι f))
    exact x.property (SimplexCategory.epi_iff_surjective.1 ef)⟩

private def faceFactor (a : (faces n).FullSubcategory)
    (x : (stdSimplex.{u}.obj a.obj.left.obj).obj k) :
    MonoFactorisation (stdSimplex.objEquiv ((faceLeg a).app k x).val) where
  I := a.obj.left.obj
  m := a.obj.hom.hom
  m_mono := a.obj.hom.property
  e := stdSimplex.objEquiv x
  fac := rfl

private def imageInclusion (a : (faces n).FullSubcategory)
    (x : (stdSimplex.{u}.obj a.obj.left.obj).obj k) :
    imageFace ((faceLeg a).app k x) ⟶ a :=
  let t := faceFactor a x
  ObjectProperty.homMk (Over.homMk
    ⟨image.lift t, show Mono (image.lift t) from mono_of_mono_fac (image.lift_fac t)⟩
    (WideSubcategory.hom_ext _ (image.lift_fac t)))

/-- The colimit calculation uses image factorization in the simplex category,
not just surjectivity of the union of codimension-one faces. -/
def boundaryIsColimit (n : ℕ) : IsColimit (boundaryCocone.{u} n) := by
  refine evaluationJointlyReflectsColimits _ fun k ↦ ?_
  refine { desc := fun s ↦ ↾fun x ↦ s.ι.app (imageFace x)
             (stdSimplex.objEquiv.symm (factorThruImage (stdSimplex.objEquiv x.val)))
           fac := ?_, uniq := ?_ }
  · intro s a
    apply ConcreteCategory.hom_ext
    intro x
    let t := faceFactor a x
    let y := stdSimplex.objEquiv.symm (factorThruImage
      (stdSimplex.objEquiv ((faceLeg a).app k x).val))
    refine (ConcreteCategory.congr_hom (s.w (imageInclusion a x)) y).symm.trans ?_
    apply congrArg (s.ι.app a)
    exact stdSimplex.objEquiv.injective (image.fac_lift t)
  · intro s m hm
    apply ConcreteCategory.hom_ext
    intro x
    let f := stdSimplex.objEquiv x.val
    let y := stdSimplex.objEquiv.symm (factorThruImage f)
    have he : (faceLeg (imageFace x)).app k y = x :=
      Subtype.ext (stdSimplex.objEquiv.injective (image.fac f))
    exact (congrArg (fun z ↦ m z) he.symm).trans (ConcreteCategory.congr_hom (hm (imageFace x)) y)

variable {M : Type v} [Category.{w} M] [HasColimitsOfSize.{0,0} M]
  {X : SimplexCategory ⥤ M} (L : SSet.{u} ⥤ M) [L.IsLeftAdjoint]
  (e : X ≅ stdSimplex ⋙ L)

/-- The comparison is an arrow isomorphism with target component the
specified frame isomorphism in degree `n`. In particular it applies with
`L := fiberRealization F c` and `e := frameIso F c`. -/
def latchingMapIso (n : ℕ) :
    Arrow.mk (latchingMap X simplexReedyCategory ⦋n⦌) ≅
      Arrow.mk (L.map (boundary n).ι) := by
  let D := (faces n).ι ⋙ simplexReedyCategory.rightSliceDomain ⦋n⦌
  let a := Functor.isoWhiskerLeft D e
  let h := (IsColimit.precomposeHomEquiv a (L.mapCocone (boundaryCocone n))).symm
    (isColimitOfPreserves L (boundaryIsColimit n))
  let t := colimit.isColimit (rightSieveDiagram X (faces n))
  refine Arrow.isoMk (t.coconePointUniqueUpToIso h) (e.app ⦋n⦌) ?_
  apply colimit.hom_ext
  intro b
  simp only [Arrow.mk_hom]
  rw [latchingMap_ι_assoc, ← Category.assoc]
  have eq := t.comp_coconePointUniqueUpToIso_hom h b
  change colimit.ι (rightSieveDiagram X (faces n)) b ≫ (t.coconePointUniqueUpToIso h).hom =
    e.hom.app b.obj.left.obj ≫ L.map (faceLeg b) at eq
  refine (congrArg (fun f ↦ f ≫ L.map (boundary n).ι) eq).trans ?_
  refine (Category.assoc (e.hom.app b.obj.left.obj) (L.map (faceLeg b)) _).trans ?_
  refine Eq.trans (congrArg (fun f ↦ e.hom.app b.obj.left.obj ≫ f)
    ((L.map_comp (faceLeg b) (boundary n).ι).symm.trans (congrArg L.map (faceLeg_ι b)))) ?_
  exact (e.hom.naturality b.obj.hom.hom).symm

include e in
/-- The entire boundary test is exactly Reedy cofibrancy, not just a
necessary test on the individual coface maps. -/
theorem boundaryTest_iff_latching (P : MorphismProperty M) [P.RespectsIso] :
    (∀ ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i → P (L.map i)) ↔
    (∀ n : ℕ, P (latchingMap X simplexReedyCategory ⦋n⦌)) := by
  constructor
  · intro hi n
    exact (P.arrow_mk_iso_iff (latchingMapIso L e n)).2 (hi _ ⟨n⟩)
  · rintro hi _ _ _ ⟨n⟩
    exact (P.arrow_mk_iso_iff (latchingMapIso L e n)).1 (hi n)

/-- Compare the relative condition (C) of HTT A.2.9.19 with the ordinary
latching condition, for any choice of objectwise initial source. -/
theorem relativeLatching_iff [HasPushouts M] (P : MorphismProperty M) [P.RespectsIso]
    {I : SimplexCategory ⥤ M} (i : I ⟶ X) (hI : ∀ k, IsInitial (I.obj k)) (n : ℕ) :
    P (relativeLatchingMap i simplexReedyCategory ⦋n⦌) ↔
      P (latchingMap X simplexReedyCategory ⦋n⦌) := by
  let f := latchingMap I simplexReedyCategory ⦋n⦌
  let g := rightSieveColimitMap i (faces n)
  have hf : IsIso f := by
    refine ⟨(hI _).to _, ?_, (hI _).hom_ext _ _⟩
    apply colimit.hom_ext
    intro a
    exact (hI a.obj.left.obj).hom_ext _ _
  have hr : IsIso (pushout.inr f g) := (IsPushout.of_hasPushout f g).isIso_inr_of_isIso
  rw [← P.cancel_left_of_respectsIso (pushout.inr f g), relativeLatchingMap]
  dsimp only [f, g]
  rw [pushout.inr_desc]

include e in
/-- Given a comparison to a constant object which is a weak equivalence
in degree zero, the two tests on a frame are exactly the cofibrancy and
objectwise weak equivalence conditions for a cosimplicial resolution.
No fibrancy of the augmentation or simplicial enrichment is needed. -/
theorem frameTests_iff_resolution [HasPushouts M] [CategoryWithCofibrations M]
    [(cofibrations M).RespectsIso] [CategoryWithWeakEquivalences M]
    [(weakEquivalences M).HasTwoOutOfThreeProperty]
    {I : SimplexCategory ⥤ M} (i : I ⟶ X) (hI : ∀ k, IsInitial (I.obj k))
    {Y : M} (p : X ⟶ (Functor.const _).obj Y) (h₀ : WeakEquivalence (p.app ⦋0⦌)) :
    ((∀ ⦃K H : SSet.{u}⦄ (j : K ⟶ H), modelCategoryQuillen.I j →
        cofibrations M (L.map j)) ∧
      (∀ n : ℕ, WeakEquivalence (X.map (SimplexCategory.isTerminalZero.from ⦋n⦌)))) ↔
    ((∀ n : ℕ, cofibrations M (relativeLatchingMap i simplexReedyCategory ⦋n⦌)) ∧
      (∀ n : ℕ, WeakEquivalence (p.app ⦋n⦌))) := by
  rw [boundaryTest_iff_latching L e]
  refine and_congr (forall_congr' fun n ↦ (relativeLatching_iff _ i hI n).symm)
    (forall_congr' fun n ↦ ?_)
  let f := SimplexCategory.isTerminalZero.from ⦋n⦌
  have eq : X.map f ≫ p.app ⦋0⦌ = p.app ⦋n⦌ := (p.naturality f).trans (Category.comp_id _)
  rw [← eq, weakEquivalence_postcomp_iff]

end

open CategoryTheory.Prod in
/-- The precise two premises of `isQuillenAdjunction_iff_frames`, with
`fiberRealization` expanded. Only the individual augmentations must be
natural in the simplex operators: compatibility in `C` is needed for `F`,
not for these witnesses. This does not assert homotopy density. -/
theorem frameTests_of_resolutions {C : Type u} [SmallCategory C]
    {M : Type v} [Category.{u} M] [HasColimits.{u} M]
    [CategoryWithCofibrations M] [(cofibrations M).RespectsIso]
    [CategoryWithWeakEquivalences M] [(weakEquivalences M).HasTwoOutOfThreeProperty]
    (F : C × SimplexCategory ⥤ M) {Y : C → M}
    (p : ∀ c, Prod.sectR c SimplexCategory ⋙ F ⟶ (Functor.const _).obj (Y c))
    (hp : ∀ c (n : ℕ), WeakEquivalence ((p c).app ⦋n⦌))
    (hi : ∀ c (n : ℕ), cofibrations M (relativeLatchingMap
      (initial.to (Prod.sectR c SimplexCategory ⋙ F)) simplexReedyCategory ⦋n⦌)) :
    letI := hasColimitsOfSizeShrink.{0,u,u,u} M
    (∀ (c : C) ⦃K H : SSet.{u}⦄ (i : K ⟶ H), modelCategoryQuillen.I i →
      cofibrations M ((uliftYoneda.{u}.leftKanExtension
        (Prod.sectR c SimplexCategory ⋙ F)).map i)) ∧
    (∀ (c : C) (n : ℕ), WeakEquivalence
      (F.map (𝟙 c ×ₘ SimplexCategory.isTerminalZero.from ⦋n⦌))) := by
  let := hasColimitsOfSizeShrink.{0,u,u,u} M
  have tests (c : C) := by
    let X := Prod.sectR c SimplexCategory ⋙ F
    let α := uliftYoneda.{u}.leftKanExtensionUnit X
    let : IsIso α := ((Presheaf.isLeftKanExtension_along_uliftYoneda_iff.{u} α).1
      inferInstance).1
    let e := asIso α
    let := (Presheaf.restrictedULiftYonedaAdjunction.{u} α).isLeftAdjoint
    exact (frameTests_iff_resolution (uliftYoneda.{u}.leftKanExtension X) e
      (initial.to X) (fun k ↦ IsInitial.isInitialObj ((evaluation _ M).obj k) _ initialIsInitial)
      (p c) (hp c 0)).2 ⟨hi c, hp c⟩
  exact ⟨fun c ↦ (tests c).1, fun c ↦ (tests c).2⟩

end HigherToposTheory.WeakExponentialLimit.Dugger
