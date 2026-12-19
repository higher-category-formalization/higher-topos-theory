module

public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
public import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Monoidal closure and closed self-enrichment

[HTT A.1.3.3–A.1.3.4, April 2017, printed p. 794](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=812).
The Mathlib monoidal opposite reverses the tensor, swaps the unitors and
inverts the associator with its arguments reversed. With the original
source tensor, left closure is `Nonempty (MonoidalClosed C)` and right
closure is `Nonempty (MonoidalClosed Cᴹᵒᵖ)`. Closedness in the source means
both conditions. The adjunction comparison below transports the right
internal hom back to the original category.

[HTT Example A.1.4.5, April 2017, printed p. 799](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=817).

For the self-enrichment below, the tensor in `V` is the reverse
of the tensor in HTT's category. Thus Mathlib's `MonoidalClosed V` is HTT right
closure, and HTT left closure is existence of right adjoints to `tensorRight a`.
The scoped `MonoidalClosed.enrichedOrdinaryCategorySelf` supplies the actual
self-enrichment. Its forward hom-factor order agrees with this reversal.
The Mathlib equations `MonoidalClosed.enrichedCategorySelf_hom` and
`MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft` identify the
enriched hom objects and postcomposition with `ihom` and its functorial
action. The corresponding precomposition equation identifies the action
of `internalHom` in the other variable. The parameter formulas below use
those actions and the self-enrichment’s ordinary hom equivalence.
-/

public section

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Functor
open scoped MonoidalClosed

namespace HigherToposTheory

/-- Right closure in HTT's tensor convention supplies Mathlib's closed
structure on the monoidal opposite. The resulting Mathlib self-enrichment
therefore uses the right internal hom of the original category. -/
@[instance_reducible] noncomputable def closedMonoidalOppositeOfRightClosure (C : Type u) [Category.{v} C]
    [MonoidalCategory C] (h : ∀ x : C, (tensorRight x).IsLeftAdjoint) :
    MonoidalClosed Cᴹᵒᵖ where
  closed x := by
    let := h (MonoidalOpposite.unmop x)
    let e := MonoidalOpposite.unmopEquiv C
    let adj := e.toAdjunction.comp ((Adjunction.ofIsLeftAdjoint
      (tensorRight (MonoidalOpposite.unmop x))).comp e.symm.toAdjunction)
    exact ⟨_, adj.ofNatIsoLeft (MonoidalOpposite.tensorLeftIso x).symm⟩

/-- The right adjoint to tensoring on the right, obtained from the chosen
internal hom in the monoidal opposite. -/
noncomputable def tensorRightAdjunctionOfMonoidalOpposite {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalClosed Cᴹᵒᵖ] (a : C) :
    tensorRight a ⊣ mopFunctor C ⋙
      ihom (MonoidalOpposite.mop a) ⋙ unmopFunctor C := by
  let e := MonoidalOpposite.mopEquiv C
  exact (e.toAdjunction.comp ((ihom.adjunction (MonoidalOpposite.mop a)).comp
    e.symm.toAdjunction)).ofNatIsoLeft
    (MonoidalOpposite.tensorRightUnmopIso (MonoidalOpposite.mop a)).symm

/-- The right tensor adjunction takes the internal-hom mate in the monoidal
opposite and transports the resulting morphism back. -/
theorem tensorRightAdjunctionOfMonoidalOpposite_homEquiv {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalClosed Cᴹᵒᵖ] (a : C) {X Y : C} (f : X ⊗ a ⟶ Y) :
    (tensorRightAdjunctionOfMonoidalOpposite a).homEquiv X Y f =
      ((ihom.adjunction (MonoidalOpposite.mop a)).homEquiv
        (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y) f.mop).unmop := by
  unfold tensorRightAdjunctionOfMonoidalOpposite
  erw [Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.comp_homEquiv, Equiv.trans_apply]
  have mopMate {U V : C} (g : U ⟶ V) :
      ((MonoidalOpposite.mopEquiv C).symm.toAdjunction.homEquiv
        (MonoidalOpposite.mop U) V) g = g.mop := by
    erw [Adjunction.homEquiv_unit]
    exact Category.id_comp _
  have unmopMate {U V : Cᴹᵒᵖ} (g : U ⟶ V) :
      ((MonoidalOpposite.mopEquiv C).toAdjunction.homEquiv U.unmop V) g = g.unmop := by
    erw [Adjunction.homEquiv_unit]
    exact Category.id_comp _
  change ((MonoidalOpposite.mopEquiv C).toAdjunction.homEquiv X
      ((ihom (MonoidalOpposite.mop a)).obj (MonoidalOpposite.mop Y)))
    (((ihom.adjunction (MonoidalOpposite.mop a)).homEquiv
      (MonoidalOpposite.mop X) (MonoidalOpposite.mop Y))
      (((MonoidalOpposite.mopEquiv C).symm.toAdjunction.homEquiv
        (MonoidalOpposite.mop (X ⊗ a)) Y) (𝟙 _ ≫ f))) = _
  erw [Category.id_comp, mopMate, unmopMate]

/-- HTT A.1.3.4, left closure in the original tensor order. -/
theorem monoidalClosed_iff_tensorLeft_isLeftAdjoint (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    Nonempty (MonoidalClosed C) ↔ ∀ a : C, (tensorLeft a).IsLeftAdjoint := by
  constructor
  · rintro ⟨h⟩ a
    let := h
    exact (ihom.adjunction a).isLeftAdjoint
  · intro h
    refine ⟨{ closed := ?_ }⟩
    intro a
    let := h a
    exact ⟨_, Adjunction.ofIsLeftAdjoint (tensorLeft a)⟩

/-- HTT A.1.3.4, right closure in the original tensor order. -/
theorem monoidalClosed_mop_iff_tensorRight_isLeftAdjoint (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    Nonempty (MonoidalClosed Cᴹᵒᵖ) ↔ ∀ a : C, (tensorRight a).IsLeftAdjoint := by
  constructor
  · rintro ⟨h⟩ a
    let := h
    exact (tensorRightAdjunctionOfMonoidalOpposite a).isLeftAdjoint
  · exact fun h ↦ ⟨closedMonoidalOppositeOfRightClosure C h⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

/-- The tensor by `a` of `x` is `x ⊗ a` in Mathlib's tensor convention.
The adjoint comparison is natural in the target of the self-enriched hom. -/
noncomputable def selfEnrichmentTensorIso (x a : V) :
    ihom (x ⊗ a) ≅ ihom x ⋙ ihom a :=
  conjugateIsoEquiv (ihom.adjunction (x ⊗ a)) ((ihom.adjunction a).comp (ihom.adjunction x))
    (tensorLeftTensor x a).symm

omit [MonoidalCategory V] [MonoidalClosed V] in
private theorem uncurry_mate {L₁ L₂ R₁ R₂ : V ⥤ V} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (α : L₂ ⟶ L₁) {z y : V} (f : z ⟶ R₁.obj y) :
    (adj₂.homEquiv z y).symm (f ≫ (conjugateEquiv adj₁ adj₂ α).app y) =
      α.app z ≫ (adj₁.homEquiv z y).symm f := by
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [conjugateEquiv_counit, ← α.naturality_assoc]

/-- Under two evaluations, the tensor comparison applies the inverse associator. -/
theorem selfEnrichmentTensorIso_uncurry {x a z y : V} (f : z ⟶ (ihom (x ⊗ a)).obj y) :
    uncurry (A := x) (uncurry (A := a) (f ≫ (selfEnrichmentTensorIso x a).hom.app y)) =
      (α_ x a z).inv ≫ uncurry f := by
  simpa only [selfEnrichmentTensorIso, conjugateIsoEquiv_apply_hom,
    Adjunction.comp_homEquiv, Equiv.symm_trans_apply, homEquiv_symm_apply_eq,
    tensorLeftTensor_inv_app, Functor.comp_obj, curriedTensor_obj_obj, Iso.symm_hom,
    MonoidalClosed.uncurry] using
    uncurry_mate (ihom.adjunction (x ⊗ a)) ((ihom.adjunction a).comp (ihom.adjunction x))
      (tensorLeftTensor x a).inv f

/-- In Mathlib's self-enrichment the tensor isomorphism is induced by the
parameter map `a ⟶ (ihom x).obj (x ⊗ a)` obtained by currying the identity.
The equation uses the ordinary hom equivalence of the self-enrichment. -/
theorem selfEnrichmentTensorIso_parameter {x a y : V} (f : x ⊗ a ⟶ y) :
    (ρ_ a).inv ≫ uncurry (eHomEquiv V f ≫ (selfEnrichmentTensorIso x a).hom.app y) =
      MonoidalClosed.curry (𝟙 (x ⊗ a)) ≫ eHomWhiskerLeft V x f := by
  rw [enrichedOrdinaryCategorySelf_homEquiv, enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
  apply uncurry_injective
  rw [uncurry_natural_left, selfEnrichmentTensorIso_uncurry, curry', uncurry_curry,
    uncurry_natural_right, uncurry_curry]
  simp only [Category.id_comp, ← Category.assoc,
    ← whiskerLeft_rightUnitor, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Maps from the cotensor parameter to the actual self-enriched hom. -/
@[expose] def selfEnrichmentCotensorPresheaf (a x : V) : Vᵒᵖ ⥤ Type v :=
  internalHom.flip.obj x ⋙ coyoneda.obj (op a)

/-- Adjunction identifies the cotensor presheaf with the hom presheaf of right tensoring. -/
noncomputable def selfEnrichmentCotensorPresheafIso (a x : V) :
    selfEnrichmentCotensorPresheaf a x ≅ (tensorRight a).op ⋙ yoneda.obj x :=
  NatIso.ofComponents (fun y ↦ (ihom.adjunction y.unop).homEquiv a x |>.symm |>.toIso)
    (by
      intro y z f
      refine ConcreteCategory.hom_ext _ _ (fun (g : a ⟶ (ihom y.unop).obj x) ↦ ?_)
      change MonoidalClosed.uncurry (g ≫ (MonoidalClosed.pre f.unop).app x) =
        f.unop ▷ a ≫ MonoidalClosed.uncurry g
      exact MonoidalClosed.uncurry_pre_app x g f.unop)

/-- A chosen right adjoint to right tensoring represents the actual presheaf
of parameter maps into the self-enriched hom. -/
noncomputable def selfEnrichmentCotensorRepresentation {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) (x : V) :
    (selfEnrichmentCotensorPresheaf a x).RepresentableBy (R.obj x) :=
  (adj.representableBy x).ofIso (selfEnrichmentCotensorPresheafIso a x).symm

/-- The cotensor parameter map in the self-enrichment is the curried counit. -/
theorem selfEnrichmentCotensorRepresentation_parameter {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) (x : V) :
    (selfEnrichmentCotensorRepresentation adj x).homEquiv (𝟙 (R.obj x)) =
      (MonoidalClosed.curry (adj.counit.app x) :
        (selfEnrichmentCotensorPresheaf a x).obj (op (R.obj x))) := by
  change (ihom.adjunction (R.obj x)).homEquiv a x
    ((adj.homEquiv (R.obj x) x).symm (𝟙 (R.obj x))) = _
  rw [adj.homEquiv_symm_id, homEquiv_apply_eq]

/-- Cotensors in the self-enrichment exist exactly when right tensoring has
right adjoints, the left-closure condition in HTT's convention. -/
theorem selfEnrichment_cotensored_iff :
    (∀ a x : V, IsRepresentable (selfEnrichmentCotensorPresheaf a x)) ↔
      ∀ a : V, (tensorRight a).IsLeftAdjoint := by
  constructor
  · intro h a
    apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
    ext x
    change IsRepresentable ((tensorRight a).op ⋙ yoneda.obj x) ↔ True
    let := h a x
    let representation := (representableBy (selfEnrichmentCotensorPresheaf a x)).ofIso
      (selfEnrichmentCotensorPresheafIso a x)
    exact iff_true_intro representation.isRepresentable
  · intro h a x
    let := h a
    exact (selfEnrichmentCotensorRepresentation
      (Adjunction.ofIsLeftAdjoint (tensorRight a)) x).isRepresentable

private def tensorRightLeftIso (a y : V) :
    tensorRight a ⋙ tensorLeft y ≅ tensorLeft y ⋙ tensorRight a :=
  NatIso.ofComponents (fun z ↦ (α_ y z a).symm) (by
    intro z z' f
    exact associator_inv_naturality_middle y f a)

private noncomputable def cotensorComparison {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) (y : V) :
    R ⋙ ihom y ≅ ihom y ⋙ R :=
  conjugateIsoEquiv ((ihom.adjunction y).comp adj) (adj.comp (ihom.adjunction y))
    (tensorRightLeftIso a y)

private theorem cotensorComparison_naturality {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) {y z : V} (f : z ⟶ y) :
    whiskerLeft R (pre f) ≫ (cotensorComparison adj z).hom =
      (cotensorComparison adj y).hom ≫ whiskerRight (pre f) R := by
  let τ : tensorLeft z ⟶ tensorLeft y := (tensoringLeft V).map f
  change whiskerLeft R (conjugateEquiv (ihom.adjunction y) (ihom.adjunction z) τ) ≫ _ =
    _ ≫ whiskerRight (conjugateEquiv (ihom.adjunction y) (ihom.adjunction z) τ) R
  rw [← conjugateEquiv_whiskerRight _ _ adj, ← conjugateEquiv_whiskerLeft _ _ adj]
  unfold cotensorComparison
  rw [conjugateIsoEquiv_apply_hom, conjugateIsoEquiv_apply_hom,
    conjugateEquiv_comp, conjugateEquiv_comp]
  congr 1
  ext t
  exact (associator_inv_naturality_left f t a).symm

/-- The right adjoint of right tensoring supplies the cotensor with its
natural internal-hom comparison. This is left closure in HTT's convention. -/
noncomputable def selfEnrichmentCotensorIso {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) (x : V) :
    internalHom.flip.obj (R.obj x) ≅ internalHom.flip.obj x ⋙ R :=
  NatIso.ofComponents (fun y ↦ (cotensorComparison adj y.unop).app x) (by
    intro y z f
    exact NatTrans.congr_app (cotensorComparison_naturality adj f.unop) x)

/-- Under the two adjunctions, the cotensor comparison applies the associator. -/
theorem selfEnrichmentCotensorIso_uncurry {a : V} {R : V ⥤ V}
    (adj : tensorRight a ⊣ R) {z y x : V} (f : z ⟶ (ihom y).obj (R.obj x)) :
    uncurry (A := y) ((adj.homEquiv z ((ihom y).obj x)).symm
      (f ≫ (selfEnrichmentCotensorIso adj x).hom.app (op y))) =
      (α_ y z a).inv ≫ (adj.homEquiv (y ⊗ z) x).symm (uncurry f) := by
  change uncurry (A := y) ((adj.homEquiv z ((ihom y).obj x)).symm
    (f ≫ (cotensorComparison adj y).hom.app x)) = _
  simpa only [cotensorComparison, conjugateIsoEquiv_apply_hom, Adjunction.comp_homEquiv,
    Equiv.symm_trans_apply, homEquiv_symm_apply_eq, tensorRightLeftIso, Functor.comp_obj,
    Functor.flip_obj_obj, curriedTensor_obj_obj, NatIso.ofComponents_hom_app, Iso.symm_hom,
    MonoidalClosed.uncurry] using
    uncurry_mate ((ihom.adjunction y).comp adj) (adj.comp (ihom.adjunction y))
      (tensorRightLeftIso a y).hom f

end HigherToposTheory
