module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter1.InjectiveDiagramCofiberedRestriction
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Pointwise homotopy right Kan extensions

[HTT Proposition A.2.8.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=852),
April 9, 2017, PDF pp. 851–852, printed pp. 833–834.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

noncomputable section

universe u v w

variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  {A : Type w} [Category.{v} A] {f : C ⥤ D} {F : C ⥤ A} {G : D ⥤ A}

/-- The actual comma projection has a unique outgoing lift of each base arrow.
The new structured arrow is obtained by postcomposing with the image of the base arrow. -/
theorem structuredArrow_proj_isCofiberedInSets (d : D) (f : C ⥤ D) :
    IsCofiberedInSets (StructuredArrow.proj d f) := by
  intro x c k
  refine ⟨{ default := ⟨⟨StructuredArrow.mk (x.hom ≫ f.map k), rfl⟩,
      StructuredArrow.homMk' x k, by simp⟩, uniq := ?_ }⟩
  rintro ⟨⟨⟨⟨⟩, y, g⟩, hy⟩, a, ha⟩
  change y = c at hy
  subst c
  have hk : a.right = k := by simpa using ha
  have hg : x.hom ≫ f.map k = g := by simpa only [hk] using StructuredArrow.w a
  subst g
  have h : a = StructuredArrow.homMk' x k := StructuredArrow.hom_ext _ _ hk
  subst a
  rfl

variable [ModelCategory A]

/-- An injectively fibrant replacement restricts along the exact comma projection.
Its map on the original diagram is the restriction of the original replacement map. -/
@[expose] def InjectiveFibrantReplacement.atStructuredArrow [IsLocallyPresentable.{u} A]
    (R : InjectiveFibrantReplacement F) (d : D) (f : C ⥤ D) :
    InjectiveFibrantReplacement (StructuredArrow.proj d f ⋙ F) where
  diagram := StructuredArrow.proj d f ⋙ R.diagram
  hom := Functor.whiskerLeft (StructuredArrow.proj d f) R.hom
  weakEquivalence x := R.weakEquivalence x.right
  fibrant := by
    change injectiveFibrations _ _ (Functor.whiskerLeft (StructuredArrow.proj d f)
      ((Functor.isTerminalConst C terminalIsTerminal).from R.diagram))
    exact IsCofiberedInSets.injectiveFibrations_restriction_of_isLocallyPresentable
      (structuredArrow_proj_isCofiberedInSets d f) _ R.fibrant

/-- The supplied transformation exhibits a homotopy right Kan extension if its
ordinary adjoint transpose into `f.ran.obj F`, followed by `f.ran.map R.hom`
for some injectively fibrant replacement `R` of `F`, is an objectwise weak equivalence. -/
@[expose] def IsHomotopyRightKanExtension [∀ H : C ⥤ A, f.HasRightKanExtension H]
    (α : f ⋙ G ⟶ F) : Prop :=
  ∃ R : InjectiveFibrantReplacement F,
    diagramWeakEquivalences D A
      (((f.ranAdjunction A).homEquiv G F α) ≫ f.ran.map R.hom)

/-- An injectively fibrant diagram needs no replacement: the counit of its ordinary right
Kan extension, whose transpose is the identity, exhibits a homotopy right Kan extension.
This is the second assertion of HTT Remark A.2.8.8. -/
theorem isHomotopyRightKanExtension_ranCounit [∀ H : C ⥤ A, f.HasRightKanExtension H]
    (hF : IsInjectivelyFibrant F) :
    IsHomotopyRightKanExtension (G := f.ran.obj F) (f.ranCounit.app F) := by
  let R : InjectiveFibrantReplacement F :=
    ⟨F, 𝟙 F, (diagramWeakEquivalences_iff _).2 fun x ↦ by
      change WeakEquivalence (𝟙 (F.obj x)); infer_instance, hF⟩
  have h : ((f.ranAdjunction A).homEquiv (f.ran.obj F) F) (f.ranCounit.app F) ≫
      f.ran.map R.hom = 𝟙 _ := by
    rw [← Functor.ranAdjunction_counit, ← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply]
    exact (Category.id_comp _).trans (f.ran.map_id F)
  refine ⟨R, h ▸ (diagramWeakEquivalences_iff _).2 fun d ↦ ?_⟩
  change WeakEquivalence (𝟙 ((f.ran.obj F).obj d))
  infer_instance

section Comparison

variable [HasLimitsOfSize.{u, u} A] [IsLocallyPresentable.{u} A]

set_option backward.isDefEq.respectTransparency false in
/-- Under the ordinary pointwise right Kan isomorphism, the component of the
replacement comparison is the comparison of the supplied comma cone. -/
theorem InjectiveFibrantReplacement.ran_comparison_app (R : InjectiveFibrantReplacement F)
    (α : f ⋙ G ⟶ F) (d : D) :
    (((f.ranAdjunction A).homEquiv G F α) ≫ f.ran.map R.hom).app d ≫
        (f.ranObjObjIsoLimit R.diagram d).hom =
      (R.atStructuredArrow d f).comparison ((Functor.RightExtension.mk G α).coneAt d) := by
  rw [← Adjunction.homEquiv_naturality_right]
  let β := (f.ranAdjunction A).homEquiv G R.diagram (α ≫ R.hom)
  have hβ : Functor.whiskerLeft f β ≫ f.ranCounit.app R.diagram = α ≫ R.hom := by
    rw [← Functor.ranAdjunction_counit]
    exact ((f.ranAdjunction A).homEquiv_counit G R.diagram β).symm.trans
      (Equiv.symm_apply_apply _ _)
  apply limit.hom_ext
  intro x
  rw [Category.assoc, Functor.ranObjObjIsoLimit_hom_π]
  change β.app d ≫ (f.ran.obj R.diagram).map x.hom ≫ _ =
    limit.lift (StructuredArrow.proj d f ⋙ R.diagram)
      ((Cone.postcompose (Functor.whiskerLeft (StructuredArrow.proj d f) R.hom)).obj
        ((Functor.RightExtension.mk G α).coneAt d)) ≫ limit.π _ x
  rw [limit.lift_π]
  change β.app d ≫ (f.ran.obj R.diagram).map x.hom ≫ _ =
    (G.map x.hom ≫ α.app x.right) ≫ R.hom.app x.right
  rw [← β.naturality_assoc, Category.assoc]
  exact congrArg (G.map x.hom ≫ ·) (NatTrans.congr_app hβ x.right)

end Comparison

set_option backward.isDefEq.respectTransparency false in
/-- For one fixed replacement of `F`, the comparison of diagrams on `D` is a weak
equivalence at `d` exactly when the comma cone at `d` passes the limit test. -/
private theorem ran_comparison_app_iff [HasLimitsOfSize.{u, u} A] [IsLocallyPresentable.{u} A]
    (R : InjectiveFibrantReplacement F) (α : f ⋙ G ⟶ F) (d : D) :
    WeakEquivalence ((((f.ranAdjunction A).homEquiv G F α) ≫ f.ran.map R.hom).app d) ↔
      WeakEquivalence ((R.atStructuredArrow d f).comparison
        ((Functor.RightExtension.mk G α).coneAt d)) := by
  rw [← R.ran_comparison_app α d, weakEquivalence_postcomp_iff]

section Combinatorial

variable [IsLocallyPresentable.{u} A] {I P : MorphismProperty A} [IsSmall.{u} I] [IsSmall.{u} P]
  (hI : I.rlp = trivialFibrations A) (hP : P.rlp = fibrations A)

include hI hP

/-- **HTT Proposition A.2.8.9.** The original transformation exhibits `G` as
the homotopy right Kan extension of `F` exactly when its canonical cone at
each `d` exhibits the homotopy limit over `StructuredArrow d f`. -/
theorem isHomotopyRightKanExtension_iff (α : f ⋙ G ⟶ F) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
    IsHomotopyRightKanExtension α ↔
      ∀ d : D, IsHomotopyLimit ((Functor.RightExtension.mk G α).coneAt d) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  constructor
  · rintro ⟨R, hR⟩ d
    exact ⟨R.atStructuredArrow d f,
      (ran_comparison_app_iff R α d).1 ((diagramWeakEquivalences_iff _).1 hR d)⟩
  · intro h
    obtain ⟨R⟩ := exists_injectiveFibrantReplacement hI hP F
    refine ⟨R, (diagramWeakEquivalences_iff _).2 fun d ↦ (ran_comparison_app_iff R α d).2 ?_⟩
    exact (isHomotopyLimit_iff_of_injectiveReplacement hI hP _ (R.atStructuredArrow d f)).1 (h d)

/-- The definition preceding HTT Remark A.2.8.8 does not depend on the choice of
the injectively fibrant replacement: every replacement of `F` decides it. -/
theorem isHomotopyRightKanExtension_iff_of_injectiveReplacement (α : f ⋙ G ⟶ F)
    (R : InjectiveFibrantReplacement F) :
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := A)
    IsHomotopyRightKanExtension α ↔ diagramWeakEquivalences D A
      (((f.ranAdjunction A).homEquiv G F α) ≫ f.ran.map R.hom) := by
  let := hasLimitsOfSize_of_isLocallyPresentable (C := A)
  refine ⟨fun h ↦ (diagramWeakEquivalences_iff _).2 fun d ↦ ?_, fun h ↦ ⟨R, h⟩⟩
  exact (ran_comparison_app_iff R α d).2
    ((isHomotopyLimit_iff_of_injectiveReplacement hI hP _ (R.atStructuredArrow d f)).1
      ((isHomotopyRightKanExtension_iff hI hP α).1 h d))

end Combinatorial

section Point

variable [HasLimitsOfSize.{u, u} A] [IsLocallyPresentable.{u} A]

/-- The projection from the comma category over the only object of the point. -/
private theorem star_structuredArrow_proj_isEquivalence (d : Discrete PUnit.{u + 1}) :
    (StructuredArrow.proj d (Functor.star C)).IsEquivalence where
  full := ⟨fun {x y} k ↦ ⟨StructuredArrow.homMk k (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun c ↦ ⟨StructuredArrow.mk (Y := c) (eqToHom (Subsingleton.elim _ _)),
    ⟨Iso.refl _⟩⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A cone on `F` is a homotopy limit cone exactly when the same transformation, read
along the functor from `C` to the point, exhibits its apex as a homotopy right Kan
extension of `F`. This is the definition of homotopy limits in HTT §A.2.8. -/
theorem isHomotopyRightKanExtension_star_iff (c : Cone F) :
    IsHomotopyRightKanExtension (f := Functor.star C)
        (G := (Functor.const (Discrete PUnit.{u + 1})).obj c.pt)
        ({ app := c.π.app, naturality := c.π.naturality } : _ ⟶ F) ↔
      IsHomotopyLimit c := by
  let α : Functor.star C ⋙ (Functor.const (Discrete PUnit.{u + 1})).obj c.pt ⟶ F :=
    { app := c.π.app, naturality := c.π.naturality }
  refine exists_congr fun R ↦ (diagramWeakEquivalences_iff _).trans ?_
  have key (d : Discrete PUnit.{u + 1}) :
      WeakEquivalence ((((((Functor.star C).ranAdjunction A).homEquiv _ F α) ≫
        (Functor.star C).ran.map R.hom).app d)) ↔ WeakEquivalence (R.comparison c) := by
    have := star_structuredArrow_proj_isEquivalence (C := C) d
    have h : R.comparison c ≫ limit.pre R.diagram (StructuredArrow.proj d (Functor.star C)) =
        (R.atStructuredArrow d (Functor.star C)).comparison
          ((Functor.RightExtension.mk _ α).coneAt d) := by
      apply limit.hom_ext
      intro x
      rw [Category.assoc, limit.pre_π]
      refine (limit.lift_π ((Cone.postcompose R.hom).obj c) x.right).trans
        (Eq.trans ?_ (limit.lift_π ((Cone.postcompose (R.atStructuredArrow d _).hom).obj
          ((Functor.RightExtension.mk _ α).coneAt d)) x).symm)
      exact congrArg (· ≫ R.hom.app x.right) (Category.id_comp (c.π.app x.right)).symm
    rw [ran_comparison_app_iff R α d, ← h, weakEquivalence_postcomp_iff]
  exact ⟨fun h ↦ (key ⟨⟨⟩⟩).1 (h _), fun h d ↦ (key d).2 h⟩

end Point

end

end HigherToposTheory
