module

public import HigherToposTheory.Chapter1.ProjectiveDiagramFiberedRestriction
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.Limits.Final

/-!
# Homotopy left Kan extensions

The projective half of [HTT §A.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=851),
announced in [Remark A.2.8.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852)
(April 9, 2017, printed p. 834). A transformation out of `F` exhibits a homotopy left Kan
extension if the left Kan extension of a projectively cofibrant replacement of `F` maps to
the target by a weak equivalence. The test does not depend on the replacement, it is
computed by homotopy colimits over the comma categories, and for the functor to the point
it is the definition of a homotopy colimit.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

noncomputable section

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {A : Type w} [Category.{v} A] [ModelCategory A] {f : C ⥤ D} {F : C ⥤ A} {G : D ⥤ A}

section HomotopyColimit

variable [IsLocallyPresentable.{u} A] {I P : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} P]
  (hI : I.rlp = trivialFibrations A) (hP : P.rlp = fibrations A)

include hI hP

/-- The weak equivalence test for the original cocone is independent of its
projectively cofibrant replacement. -/
theorem isHomotopyColimit_iff_of_projectiveReplacement (c : Cocone F)
    (R : ProjectiveCofibrantReplacement F) :
    IsHomotopyColimit c ↔ WeakEquivalence (R.comparison c) := by
  refine ⟨?_, fun h ↦ ⟨R, h⟩⟩
  rintro ⟨S, hS⟩
  let := projectiveDiagramModelCategory C A I P hI hP
  obtain ⟨hfib, hweak, hcof⟩ := projectiveDiagramModelCategory_classes (J := C) I P hI hP
  have adj : IsQuillenAdjunction (colimConstAdj (J := C) (C := A)) := by
    constructor
    · intro X Y i hi
      rw [← trivialFibrations_llp] at hi ⊢
      intro U V p hp
      apply (colimConstAdj.hasLiftingProperty_iff i p).2
      refine hi _ ⟨?_, ?_⟩
      · rw [hfib]; exact fun _ ↦ hp.1
      · rw [hweak]; exact fun _ ↦ hp.2
    · intro X Y i hi
      rw [← fibrations_llp] at hi ⊢
      intro U V p hp
      apply (colimConstAdj.hasLiftingProperty_iff i p).2
      refine hi _ ?_
      rw [hfib]; exact fun _ ↦ hp
  let d := factorizationData (cofibrations (C ⥤ A)) (trivialFibrations (C ⥤ A)) (initial.to F)
  have hd : IsCofibrant d.Z := (cofibration_iff _).2 (by
    rw [Subsingleton.elim (initial.to d.Z) d.i]
    exact d.hi)
  have : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  have compare (T : ProjectiveCofibrantReplacement F) :
      WeakEquivalence (colimit.desc d.Z ((Cocone.precompose d.p).obj c)) ↔
        WeakEquivalence (T.comparison c) := by
    have : IsCofibrant T.diagram := (isProjectivelyCofibrant_iff_isCofibrant hcof _).1 T.cofibrant
    have : HasLiftingProperty (initial.to T.diagram) d.p :=
      hasLiftingProperty_of_wfs _ _ (mem_cofibrations _) d.hp
    let sq : CommSq (initial.to d.Z) (initial.to T.diagram) d.p T.hom := ⟨Subsingleton.elim _ _⟩
    have : WeakEquivalence T.hom := (weakEquivalence_iff _).2 (hweak ▸ T.weakEquivalence)
    have : WeakEquivalence sq.lift := weakEquivalence_of_postcomp_of_fac sq.fac_right
    have : WeakEquivalence (colimMap sq.lift) := adj.map_cofibrant_weakEquivalence sq.lift
    have eq : colimMap sq.lift ≫ colimit.desc d.Z ((Cocone.precompose d.p).obj c) =
        T.comparison c := by
      apply colimit.hom_ext
      intro j
      rw [ι_colimMap_assoc, colimit.ι_desc, T.ι_comparison]
      change _ ≫ d.p.app j ≫ _ = _
      rw [← Category.assoc, ← NatTrans.comp_app, sq.fac_right]
    rw [← eq, weakEquivalence_precomp_iff]
  exact (compare R).1 ((compare S).2 hS)

end HomotopyColimit

/-- A projectively cofibrant replacement restricts along the exact comma projection.
Its map to the original diagram is the restriction of the original replacement map. -/
@[expose] def ProjectiveCofibrantReplacement.atCostructuredArrow [HasProducts.{u} A]
    (R : ProjectiveCofibrantReplacement F) (f : C ⥤ D) (d : D) :
    ProjectiveCofibrantReplacement (CostructuredArrow.proj f d ⋙ F) where
  diagram := CostructuredArrow.proj f d ⋙ R.diagram
  hom := Functor.whiskerLeft (CostructuredArrow.proj f d) R.hom
  weakEquivalence x := R.weakEquivalence x.left
  cofibrant := by
    change projectiveCofibrations _ _ (Functor.whiskerLeft (CostructuredArrow.proj f d)
      ((Functor.isInitialConst C initialIsInitial).to R.diagram))
    exact (costructuredArrow_proj_isFiberedInSets f d).projectiveCofibrations_restriction _
      R.cofibrant

/-- The supplied transformation exhibits a homotopy left Kan extension if, for some
projectively cofibrant replacement `R` of `F`, the map `f.lan.map R.hom` followed by its
ordinary adjoint transpose out of `f.lan.obj F` is an objectwise weak equivalence. -/
@[expose] def IsHomotopyLeftKanExtension [∀ H : C ⥤ A, f.HasLeftKanExtension H]
    (α : F ⟶ f ⋙ G) : Prop :=
  ∃ R : ProjectiveCofibrantReplacement F,
    diagramWeakEquivalences D A
      (f.lan.map R.hom ≫ ((f.lanAdjunction A).homEquiv F G).symm α)

/-- A projectively cofibrant diagram needs no replacement: the unit of its ordinary left
Kan extension, whose transpose is the identity, exhibits a homotopy left Kan extension.
This is the dual of the second assertion of HTT Remark A.2.8.8. -/
theorem isHomotopyLeftKanExtension_lanUnit [∀ H : C ⥤ A, f.HasLeftKanExtension H]
    (hF : IsProjectivelyCofibrant F) :
    IsHomotopyLeftKanExtension (G := f.lan.obj F) (f.lanUnit.app F) := by
  let R : ProjectiveCofibrantReplacement F :=
    ⟨F, 𝟙 F, (diagramWeakEquivalences_iff _).2 fun x ↦ by
      change WeakEquivalence (𝟙 (F.obj x)); infer_instance, hF⟩
  have h : f.lan.map R.hom ≫
      ((f.lanAdjunction A).homEquiv F (f.lan.obj F)).symm (f.lanUnit.app F) = 𝟙 _ := by
    rw [← Functor.lanAdjunction_unit, ← Adjunction.homEquiv_id, Equiv.symm_apply_apply]
    exact (Category.comp_id _).trans (f.lan.map_id F)
  refine ⟨R, h ▸ (diagramWeakEquivalences_iff _).2 fun d ↦ ?_⟩
  change WeakEquivalence (𝟙 ((f.lan.obj F).obj d))
  infer_instance

section Comparison

variable [HasColimitsOfSize.{u, u} A] [HasProducts.{u} A]

set_option backward.isDefEq.respectTransparency false in
/-- Under the ordinary pointwise left Kan isomorphism, the component of the
replacement comparison is the comparison of the supplied comma cocone. -/
theorem ProjectiveCofibrantReplacement.lan_comparison_app (R : ProjectiveCofibrantReplacement F)
    (α : F ⟶ f ⋙ G) (d : D) :
    (f.leftKanExtensionObjIsoColimit R.diagram d).inv ≫
        (f.lan.map R.hom ≫ ((f.lanAdjunction A).homEquiv F G).symm α).app d =
      (R.atCostructuredArrow f d).comparison ((Functor.LeftExtension.mk G α).coconeAt d) := by
  rw [← Adjunction.homEquiv_naturality_left_symm]
  let β := ((f.lanAdjunction A).homEquiv R.diagram G).symm (R.hom ≫ α)
  have hβ : f.lanUnit.app R.diagram ≫ Functor.whiskerLeft f β = R.hom ≫ α := by
    rw [← Functor.lanAdjunction_unit]
    exact ((f.lanAdjunction A).homEquiv_unit R.diagram G β).symm.trans
      (Equiv.apply_symm_apply _ _)
  apply colimit.hom_ext
  intro x
  rw [Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc]
  refine Eq.trans ?_ ((R.atCostructuredArrow f d).ι_comparison
    ((Functor.LeftExtension.mk G α).coconeAt d) x).symm
  change (f.lanUnit.app R.diagram).app x.left ≫ (f.lan.obj R.diagram).map x.hom ≫ β.app d =
    R.hom.app x.left ≫ α.app x.left ≫ G.map x.hom
  rw [β.naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ G.map x.hom) (NatTrans.congr_app hβ x.left)

set_option backward.isDefEq.respectTransparency false in
/-- For one fixed replacement of `F`, the comparison of diagrams on `D` is a weak
equivalence at `d` exactly when the comma cocone at `d` passes the colimit test. -/
private theorem lan_comparison_app_iff (R : ProjectiveCofibrantReplacement F)
    (α : F ⟶ f ⋙ G) (d : D) :
    WeakEquivalence ((f.lan.map R.hom ≫ ((f.lanAdjunction A).homEquiv F G).symm α).app d) ↔
      WeakEquivalence ((R.atCostructuredArrow f d).comparison
        ((Functor.LeftExtension.mk G α).coconeAt d)) := by
  rw [← R.lan_comparison_app α d, weakEquivalence_precomp_iff]

/-- The projection from the comma category over the only object of the point. -/
private theorem star_costructuredArrow_proj_isEquivalence (d : Discrete PUnit.{u + 1}) :
    (CostructuredArrow.proj (Functor.star C) d).IsEquivalence where
  full := ⟨fun {x y} k ↦ ⟨CostructuredArrow.homMk k (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨CostructuredArrow.mk (Y := c) (eqToHom (Subsingleton.elim _ _)),
    ⟨Iso.refl _⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A cocone on `F` is a homotopy colimit cocone exactly when the same transformation,
read along the functor from `C` to the point, exhibits its apex as a homotopy left Kan
extension of `F`. -/
theorem isHomotopyLeftKanExtension_star_iff (c : Cocone F) :
    IsHomotopyLeftKanExtension (f := Functor.star C)
        (G := (Functor.const (Discrete PUnit.{u + 1})).obj c.pt)
        ({ app := c.ι.app, naturality := c.ι.naturality } : F ⟶ _) ↔
      IsHomotopyColimit c := by
  let α : F ⟶ Functor.star C ⋙ (Functor.const (Discrete PUnit.{u + 1})).obj c.pt :=
    { app := c.ι.app, naturality := c.ι.naturality }
  refine exists_congr fun R ↦ (diagramWeakEquivalences_iff _).trans ?_
  have key (d : Discrete PUnit.{u + 1}) :
      WeakEquivalence (((Functor.star C).lan.map R.hom ≫
        (((Functor.star C).lanAdjunction A).homEquiv F _).symm α).app d) ↔
        WeakEquivalence (R.comparison c) := by
    have := star_costructuredArrow_proj_isEquivalence (C := C) d
    have h : colimit.pre R.diagram (CostructuredArrow.proj (Functor.star C) d) ≫ R.comparison c =
        (R.atCostructuredArrow (Functor.star C) d).comparison
          ((Functor.LeftExtension.mk _ α).coconeAt d) := by
      apply colimit.hom_ext
      intro x
      rw [colimit.ι_pre_assoc, ProjectiveCofibrantReplacement.ι_comparison]
      refine Eq.trans ?_ ((R.atCostructuredArrow (Functor.star C) d).ι_comparison
        ((Functor.LeftExtension.mk _ α).coconeAt d) x).symm
      exact congrArg (R.hom.app x.left ≫ ·) (Category.comp_id (c.ι.app x.left)).symm
    rw [lan_comparison_app_iff R α d, ← h, weakEquivalence_precomp_iff]
  exact ⟨fun h ↦ (key ⟨⟨⟩⟩).1 (h _), fun h d ↦ (key d).2 h⟩

end Comparison

section Combinatorial

variable [IsLocallyPresentable.{u} A] {I P : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} P]
  (hI : I.rlp = trivialFibrations A) (hP : P.rlp = fibrations A)

include hI hP

/-- **The dual of HTT Proposition A.2.8.9.** The original transformation exhibits `G` as
the homotopy left Kan extension of `F` exactly when its canonical cocone at
each `d` exhibits the homotopy colimit over `CostructuredArrow f d`. -/
theorem isHomotopyLeftKanExtension_iff (α : F ⟶ f ⋙ G) :
    IsHomotopyLeftKanExtension α ↔
      ∀ d : D, IsHomotopyColimit ((Functor.LeftExtension.mk G α).coconeAt d) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  constructor
  · rintro ⟨R, hR⟩ d
    exact ⟨R.atCostructuredArrow f d,
      (lan_comparison_app_iff R α d).1 ((diagramWeakEquivalences_iff _).1 hR d)⟩
  · intro h
    obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hI hP F
    refine ⟨R, (diagramWeakEquivalences_iff _).2 fun d ↦ (lan_comparison_app_iff R α d).2 ?_⟩
    exact (isHomotopyColimit_iff_of_projectiveReplacement hI hP _
      (R.atCostructuredArrow f d)).1 (h d)

/-- The definition of homotopy left Kan extensions does not depend on the choice of the
projectively cofibrant replacement: every replacement of `F` decides it. -/
theorem isHomotopyLeftKanExtension_iff_of_projectiveReplacement (α : F ⟶ f ⋙ G)
    (R : ProjectiveCofibrantReplacement F) :
    IsHomotopyLeftKanExtension α ↔ diagramWeakEquivalences D A
      (f.lan.map R.hom ≫ ((f.lanAdjunction A).homEquiv F G).symm α) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  refine ⟨fun h ↦ (diagramWeakEquivalences_iff _).2 fun d ↦ ?_, fun h ↦ ⟨R, h⟩⟩
  exact (lan_comparison_app_iff R α d).2
    ((isHomotopyColimit_iff_of_projectiveReplacement hI hP _ (R.atCostructuredArrow f d)).1
      ((isHomotopyLeftKanExtension_iff hI hP α).1 h d))

/-- Every diagram has a projectively cofibrant replacement whose ordinary left Kan extension
is a homotopy left Kan extension, for each functor `f` out of the index category. -/
theorem exists_replacement_isHomotopyLeftKanExtension_lanUnit (f : C ⥤ D)
    (F : C ⥤ A) : ∃ R : ProjectiveCofibrantReplacement F,
      IsHomotopyLeftKanExtension (G := f.lan.obj R.diagram) (f.lanUnit.app R.diagram) :=
  (exists_projectiveCofibrantReplacement hI hP F).elim fun R ↦
    ⟨R, isHomotopyLeftKanExtension_lanUnit R.cofibrant⟩

end Combinatorial

end

end HigherToposTheory
