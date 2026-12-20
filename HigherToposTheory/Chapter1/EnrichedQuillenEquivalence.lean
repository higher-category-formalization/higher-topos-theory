module

public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BifibrantObjectHomotopy
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Detecting Quillen equivalences on enriched bifibrant objects

The corrected [HTT Proposition A.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873)
uses the mate `F (S ⊗ X) ⟶ S ⊗ F X` of the enriched right adjoint.
See [Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938)
for the variance correction to the printed tensor comparison.

The two objectwise Quillen conditions used here follow by specializing the
tensor pushout-product axiom to the initial-object cofibration in either
variable. The tensor–hom adjunction supplies the actual enriched hom functor.
For bifibrant objects, specializing to the cofibrant monoidal unit compares the
enriched homotopy homs with the ordinary homs in the model localization.
The assumptions and comparisons are independent of the object and hom universes.
-/

public section

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra
  Limits MorphismProperty Opposite

namespace HigherToposTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe v₀ v₁ v₂ u₀ u₁ u₂

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

section LocalizedHomEquiv

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R : B ⥤ A}
  {adj : L ⊣ R} (q : IsQuillenAdjunction adj)

private noncomputable def localizedHomEquiv (X : A) (Y : B)
    [IsCofibrant X] [IsFibrant Y] :
    ((Q[B]).obj (L.obj X) ⟶ (Q[B]).obj Y) ≃
      ((Q[A]).obj X ⟶ (Q[A]).obj (R.obj Y)) where
  toFun z := q.derivedAdjunction.homEquiv _ _ (q.leftComparison.app X ≫ z) ≫
    inv (q.rightComparison.app Y)
  invFun z := inv (q.leftComparison.app X) ≫
    (q.derivedAdjunction.homEquiv _ _).symm (z ≫ q.rightComparison.app Y)
  left_inv z := by simp [Category.assoc]
  right_inv z := by simp [← Category.assoc]

private theorem localizedHomEquiv_map {X : A} {Y : B}
    [IsCofibrant X] [IsFibrant Y] (f : L.obj X ⟶ Y) :
    localizedHomEquiv q X Y ((Q[B]).map f) = (Q[A]).map (adj.homEquiv X Y f) := by
  simp [localizedHomEquiv, q.derived_homEquiv]

end LocalizedHomEquiv

variable (V : Type u₀) [Category.{v₀} V] [MonoidalCategory V] [ModelCategory V]
  (C : Type u₁) [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]

/-- The ordinary enriched hom functor of a fixed object. -/
abbrev enrichedHomFunctor (X : C) : C ⥤ V where
  obj Y := X ⟶[V] Y
  map := eHomWhiskerLeft V X
  map_id := eHomWhiskerLeft_id V X
  map_comp := eHomWhiskerLeft_comp V X

/-- The tensor and its ordinary adjunctions used by an enriched model category. -/
structure EnrichedModelTensors where
  /-- The actual tensor, curried in the enriching variable. -/
  tensor : V ⥤ C ⥤ C
  /-- Tensoring an object by an enriching parameter represents the enriched hom. -/
  tensorHom (X : C) : tensor.flip.obj X ⊣ enrichedHomFunctor V C X
  /-- Tensoring with a cofibrant object is a left Quillen functor on the enrichment. -/
  tensorHomQuillen (X : C) [IsCofibrant X] : IsQuillenAdjunction (tensorHom X)
  /-- The representing bijection intertwines precomposition in the object variable. -/
  hom_naturality {X X' Y : C} {S : V} (f : X ⟶ X')
      (a : (tensor.obj S).obj X' ⟶ Y) :
    (tensorHom X).homEquiv S Y ((tensor.obj S).map f ≫ a) =
    (tensorHom X').homEquiv S Y a ≫ eHomWhiskerRight V f Y
  /-- Tensoring by a cofibrant parameter is a left Quillen functor on objects. -/
  cotensorQuillen (S : V) [IsCofibrant S] :
    ∃ R : C ⥤ C, ∃ a : tensor.obj S ⊣ R, IsQuillenAdjunction a
  /-- Tensoring by the unit agrees with the underlying category. -/
  unitIso : tensor.obj (𝟙_ V) ≅ 𝟭 C
  /-- The unit adjunction is the underlying enriched hom identification. -/
  unit_homEquiv {X Y : C} (f : X ⟶ Y) :
    (tensorHom X).homEquiv (𝟙_ V) Y (unitIso.hom.app X ≫ f) = eHomEquiv V f


private theorem leftCofibrant {A : Type u₁} {B : Type u₂} [Category.{v₁} A]
    [Category.{v₂} B] [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R : B ⥤ A}
    {a : L ⊣ R} (q : IsQuillenAdjunction a) (X : A) [IsCofibrant X] :
    IsCofibrant (L.obj X) := by
  let := a.isLeftAdjoint
  have h : Cofibration (L.map (initial.to X)) :=
    (cofibration_iff _).2 (q.map_cofibration _ ((cofibration_iff _).1 inferInstance))
  rw [isCofibrant_iff]
  rw [show initial.to (L.obj X) = initialComparison L ≫ L.map (initial.to X)
    from initialIsInitial.hom_ext _ _]
  infer_instance

private theorem rightFibrant {A : Type u₁} {B : Type u₂} [Category.{v₁} A]
    [Category.{v₂} B] [ModelCategory A] [ModelCategory B] {L : A ⥤ B} {R : B ⥤ A}
    {a : L ⊣ R} (q : IsQuillenAdjunction a) (Y : B) [IsFibrant Y] :
    IsFibrant (R.obj Y) := by
  let := a.isRightAdjoint
  have h : Fibration (R.map (terminal.from Y)) := (fibration_iff _).2 (by
    rw [← trivialCofibrations_rlp]
    intro X X' i hi
    exact (a.hasLiftingProperty_iff i (terminal.from Y)).1
      (by
        have hm := q.map_trivialCofibration i hi
        have hf : fibrations B (terminal.from Y) := (fibration_iff _).1 inferInstance
        rw [← trivialCofibrations_rlp] at hf
        exact hf _ hm))
  rw [isFibrant_iff]
  rw [show terminal.from (R.obj Y) = R.map (terminal.from Y) ≫ terminalComparison R
    from terminalIsTerminal.hom_ext _ _]
  infer_instance

private theorem QuillenLeftMapWeakEquivalence {A : Type u₁} {B : Type u₂}
    [Category.{v₁} A] [Category.{v₂} B] [ModelCategory A] [ModelCategory B]
    {L : A ⥤ B} {R : B ⥤ A} {a : L ⊣ R} (q : IsQuillenAdjunction a)
    {X X' : A} [IsCofibrant X] [IsCofibrant X'] (f : X ⟶ X') [WeakEquivalence f] :
    WeakEquivalence (L.map f) := by
  have h := q.leftComparison.naturality f
  change q.leftDerived.map ((Q[A]).map f) ≫ q.leftComparison.app X' =
    q.leftComparison.app X ≫ (Q[B]).map (L.map f) at h
  have : IsIso ((Q[A]).map f) := (weakEquivalence_iff_localization_isIso f).1 inferInstance
  apply (weakEquivalence_iff_localization_isIso _).2
  exact (isIso_comp_left_iff (q.leftComparison.app X) _).1 (by rw [← h]; infer_instance)

private theorem isIso_of_cofibrant_test {M : Type u₀} [Category.{v₀} M] [ModelCategory M]
    {A B : (weakEquivalences M).Localization} (f : A ⟶ B)
    (h : ∀ (X : M) [IsCofibrant X],
      Function.Bijective (fun g : (Q[M]).obj X ⟶ A => g ≫ f)) : IsIso f := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let X := (Q[M]).objPreimage T
  let r := CofibrantObject.HoCat.pResolutionObj X
  have : IsIso ((Q[M]).map r) := (weakEquivalence_iff_localization_isIso r).1 inferInstance
  let e := asIso ((Q[M]).map r) ≪≫ (Q[M]).objObjPreimageIso T
  let g := ((Iso.homCongr e.symm (Iso.refl A)).trans
      (Equiv.ofBijective _ (h _))).trans (Iso.homCongr e (Iso.refl B))
  convert g.bijective using 1
  funext u
  simp [g, Iso.homCongr]

variable {V C} (M : EnrichedModelTensors V C)

include M in
private theorem hom_fibrant {X Y : C} [IsCofibrant X] [IsFibrant Y] :
    IsFibrant (X ⟶[V] Y) :=
  rightFibrant (M.tensorHomQuillen X) Y

include M in
private theorem precomposition_weakEquivalence {X X' Y : C}
    [IsCofibrant X] [IsCofibrant X'] [IsFibrant Y] (f : X ⟶ X') [WeakEquivalence f] :
    WeakEquivalence (eHomWhiskerRight V f Y) := by
  let := hom_fibrant M (X := X) (Y := Y)
  let := hom_fibrant M (X := X') (Y := Y)
  apply (weakEquivalence_iff_localization_isIso _).2
  apply isIso_of_cofibrant_test
  intro S _
  let q := M.tensorHomQuillen X
  let q' := M.tensorHomQuillen X'
  let := leftCofibrant q S
  let := leftCofibrant q' S
  obtain ⟨R, a, ha⟩ := M.cotensorQuillen S
  have hf := QuillenLeftMapWeakEquivalence ha f
  let : IsIso ((Q[C]).map ((M.tensor.obj S).map f)) :=
    (weakEquivalence_iff_localization_isIso _).1 hf
  let e := ((localizedHomEquiv q' S Y).symm.trans
      (Iso.homCongr (asIso ((Q[C]).map ((M.tensor.obj S).map f))).symm (Iso.refl _))).trans
      (localizedHomEquiv q S Y)
  suffices he : (fun g : (Q[V]).obj S ⟶ (Q[V]).obj (X' ⟶[V] Y) =>
      g ≫ (Q[V]).map (eHomWhiskerRight V f Y)) = e from he ▸ e.bijective
  funext g
  obtain ⟨k, hk⟩ := map_surjective_of_isLocalization (Q[V]) S (X' ⟶[V] Y) g
  let b := ((M.tensorHom X').homEquiv S Y).symm k
  have hb : localizedHomEquiv q' S Y ((Q[C]).map b) = g := by
    rw [localizedHomEquiv_map]
    dsimp only [b]
    rw [Equiv.apply_symm_apply]
    exact hk
  rw [← hb]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, asIso_hom]
  rw [← Functor.map_comp, localizedHomEquiv_map]
  exact (Functor.map_comp (Q[V]) _ _).symm.trans
    ((congrArg ((Q[V]).map) (M.hom_naturality f b).symm).trans
      (localizedHomEquiv_map q (X := S) (Y := Y) ((M.tensor.obj S).map f ≫ b)).symm)


variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory V D]

/-- The ordinary functor determined by an enriched functor on the same underlying categories. -/
abbrev enrichedUnderlying (G : EnrichedFunctor V D C) : D ⥤ C where
  obj := G.obj
  map f := (eHomEquiv V).symm (eHomEquiv V f ≫ G.map _ _)
  map_id X := (ForgetEnrichment.equivInverse V D ⋙ G.forget ⋙
    ForgetEnrichment.equivFunctor V C).map_id X
  map_comp f g := (ForgetEnrichment.equivInverse V D ⋙ G.forget ⋙
    ForgetEnrichment.equivFunctor V C).map_comp f g

variable {F : C ⥤ D} {G : EnrichedFunctor V D C}
  (adj : F ⊣ enrichedUnderlying G)

omit [ModelCategory V] [ModelCategory C] [ModelCategory D] in
private theorem enrichedUnderlying_map {X Y : D} (f : X ⟶ Y) :
    eHomEquiv V ((enrichedUnderlying G).map f) = eHomEquiv V f ≫ G.map X Y := by
  exact Equiv.apply_symm_apply (eHomEquiv V) _

omit [ModelCategory V] [ModelCategory C] [ModelCategory D] in
@[reassoc]
private theorem enriched_map_whisker_left {Y Y' : D} (f : Y ⟶ Y') (X : D) :
    eHomWhiskerLeft V X f ≫ G.map X Y' =
      G.map X Y ≫ eHomWhiskerLeft V (G.obj X) ((enrichedUnderlying G).map f) := by
  simp only [eHomWhiskerLeft, Category.assoc, G.map_comp,
    tensorHom_def']
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, whisker_exchange_assoc]
  simp only [rightUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]

omit [ModelCategory V] [ModelCategory C] [ModelCategory D] in
private theorem enriched_map_whisker_right {X X' : D} (f : X ⟶ X') (Y : D) :
    eHomWhiskerRight V f Y ≫ G.map X Y =
      G.map X' Y ≫ eHomWhiskerRight V ((enrichedUnderlying G).map f) (G.obj Y) := by
  simp only [eHomWhiskerRight, Category.assoc, G.map_comp,
    tensorHom_def]
  rw [← comp_whiskerRight_assoc, ← whisker_exchange_assoc]
  simp only [leftUnitor_inv_naturality_assoc, Equiv.apply_symm_apply]

/-- The hom map obtained by applying the right adjoint and precomposing with the unit. -/
@[expose] def enrichedAdjunctionHom (X : C) (Y : D) :
    (F.obj X ⟶[V] Y) ⟶ (X ⟶[V] G.obj Y) :=
  G.map _ _ ≫ eHomWhiskerRight V (adj.unit.app X) _

omit [ModelCategory V] [ModelCategory C] [ModelCategory D] in
private theorem enrichedAdjunctionHom_naturality (X : C) {Y Y' : D} (f : Y ⟶ Y') :
    eHomWhiskerLeft V (F.obj X) f ≫ enrichedAdjunctionHom adj X Y' =
      enrichedAdjunctionHom adj X Y ≫
        eHomWhiskerLeft V X ((enrichedUnderlying G).map f) := by
  simp only [enrichedAdjunctionHom, Category.assoc, enriched_map_whisker_left_assoc]
  rw [eHom_whisker_exchange]
  rfl

variable (N : EnrichedModelTensors V D)

private def homTest (X : C) (Y : D) (S : V)
    (k : (N.tensor.obj S).obj (F.obj X) ⟶ Y) :
    F.obj ((M.tensor.obj S).obj X) ⟶ Y :=
  (adj.homEquiv _ _).symm (((M.tensorHom X).homEquiv S (G.obj Y)).symm
    ((N.tensorHom (F.obj X)).homEquiv S Y k ≫ enrichedAdjunctionHom adj X Y))

/-- The tensor mate determined by the enriched right adjoint. -/
def enrichedTensorMate (X : C) (S : V) :
    F.obj ((M.tensor.obj S).obj X) ⟶ (N.tensor.obj S).obj (F.obj X) :=
  homTest M adj N X _ S (𝟙 _)

private theorem homTest_naturality (X : C) {Y Y' : D} (S : V)
    (k : (N.tensor.obj S).obj (F.obj X) ⟶ Y) (f : Y ⟶ Y') :
    homTest M adj N X Y' S (k ≫ f) = homTest M adj N X Y S k ≫ f := by
  unfold homTest
  rw [← adj.homEquiv_naturality_right_symm]
  congr 1
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Adjunction.homEquiv_naturality_right]
  change (_ ≫ eHomWhiskerLeft V (F.obj X) f) ≫ _ =
    (_ ≫ _) ≫ eHomWhiskerLeft V X ((enrichedUnderlying G).map f)
  simp only [Category.assoc]
  rw [enrichedAdjunctionHom_naturality]

private theorem homTest_eq (X : C) (Y : D) (S : V)
    (k : (N.tensor.obj S).obj (F.obj X) ⟶ Y) :
    homTest M adj N X Y S k = enrichedTensorMate M adj N X S ≫ k := by
  have h := homTest_naturality M adj N X S (𝟙 _) k
  rw [Category.id_comp] at h
  exact h


/-- The mate acts on each ordinary hom test by precomposition with the original tensor
comparison. The right side is the actual map induced by the enriched right adjoint. -/
theorem enrichedTensorMate_comp_homEquiv (X : C) (Y : D) (S : V)
    (k : (N.tensor.obj S).obj (F.obj X) ⟶ Y) :
    ((M.tensorHom X).homEquiv S (G.obj Y))
        ((adj.homEquiv ((M.tensor.obj S).obj X) Y) (enrichedTensorMate M adj N X S ≫ k)) =
      ((N.tensorHom (F.obj X)).homEquiv S Y k) ≫ enrichedAdjunctionHom adj X Y := by
  rw [← homTest_eq]
  simp [homTest]

variable (q : IsQuillenAdjunction adj) (unitCofibrant : IsCofibrant (𝟙_ V))
  (allCofibrant : ∀ X : C, IsCofibrant X)

/-- Local weak equivalences and essential surjectivity on the homotopy category of
the full subcategory of bifibrant objects. -/
def IsBifibrantEnrichedWeakEquivalence : Prop :=
  (∀ X Y : BifibrantObject D, WeakEquivalence (G.map X.1 Y.1)) ∧
  (∀ X : BifibrantObject C, ∃ Y : BifibrantObject D,
    Nonempty ((Q[C]).obj (G.obj Y.1) ≅ (Q[C]).obj X.1))

include q in
private theorem mixedMap_weakEquivalence
    (mateWE : ∀ (X : C) (S : V) [IsCofibrant X] [IsCofibrant S],
      WeakEquivalence (enrichedTensorMate M adj N X S))
    (X : C) (Y : D) [IsCofibrant X] [IsFibrant Y] :
    WeakEquivalence (enrichedAdjunctionHom adj X Y) := by
  let := leftCofibrant q X
  let : IsFibrant (G.obj Y) := rightFibrant q Y
  let := hom_fibrant N (X := F.obj X) (Y := Y)
  let := hom_fibrant M (X := X) (Y := G.obj Y)
  apply (weakEquivalence_iff_localization_isIso _).2
  apply isIso_of_cofibrant_test
  intro S _
  let qD := N.tensorHomQuillen (F.obj X)
  let qC := M.tensorHomQuillen X
  let : IsCofibrant ((N.tensor.obj S).obj (F.obj X)) := leftCofibrant qD S
  let : IsCofibrant ((M.tensor.obj S).obj X) := leftCofibrant qC S
  have hb := mateWE X S
  let : IsIso ((Q[D]).map (enrichedTensorMate M adj N X S)) :=
    (weakEquivalence_iff_localization_isIso _).1 hb
  let e := (((localizedHomEquiv qD S Y).symm.trans
      (Iso.homCongr (asIso ((Q[D]).map (enrichedTensorMate M adj N X S))).symm
        (Iso.refl _))).trans (localizedHomEquiv q ((M.tensor.obj S).obj X) Y)).trans
          (localizedHomEquiv qC S (G.obj Y))
  suffices he : (fun g : (Q[V]).obj S ⟶ (Q[V]).obj (F.obj X ⟶[V] Y) =>
      g ≫ (Q[V]).map (enrichedAdjunctionHom adj X Y)) = e from he ▸ e.bijective
  funext g
  obtain ⟨k, hk⟩ := map_surjective_of_isLocalization (Q[V]) S (F.obj X ⟶[V] Y) g
  let b := ((N.tensorHom (F.obj X)).homEquiv S Y).symm k
  have hb : localizedHomEquiv qD S Y ((Q[D]).map b) = g := by
    rw [localizedHomEquiv_map]
    dsimp only [b]
    rw [Equiv.apply_symm_apply]
    exact hk
  rw [← hb]
  simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply, Iso.symm_inv,
    Iso.refl_hom, Category.comp_id, asIso_hom]
  rw [← Functor.map_comp, localizedHomEquiv_map, localizedHomEquiv_map]
  have h := localizedHomEquiv_map qC (X := S) (Y := G.obj Y)
    ((adj.homEquiv ((M.tensor.obj S).obj X) Y) (enrichedTensorMate M adj N X S ≫ b))
  have htest := enrichedTensorMate_comp_homEquiv M adj N X Y S b
  exact (Functor.map_comp (Q[V]) _ _).symm.trans
    ((congrArg ((Q[V]).map) htest.symm).trans h.symm)

include q allCofibrant in
private theorem enrichedWE_of_quillen
    (mateWE : ∀ (X : C) (S : V) [IsCofibrant X] [IsCofibrant S],
      WeakEquivalence (enrichedTensorMate M adj N X S))
    (hc : q.WeakEquivalenceCriterion) :
    IsBifibrantEnrichedWeakEquivalence (V := V) (G := G) := by
  constructor
  · intro X Y
    let : IsFibrant (G.obj Y.1) := rightFibrant q Y.1
    let := allCofibrant (G.obj X.1)
    let := leftCofibrant q (G.obj X.1)
    let c : F.obj (G.obj X.1) ⟶ X.1 := adj.counit.app X.1
    let h : WeakEquivalence c := by
      have hh := (hc (G.obj X.1) X.1 (𝟙 _)).1 inferInstance
      rw [Adjunction.homEquiv_counit, F.map_id, Category.id_comp] at hh
      exact hh
    let i := eHomWhiskerRight V c Y.1
    have hi : WeakEquivalence i := precomposition_weakEquivalence N c
    have hm := mixedMap_weakEquivalence M adj N q mateWE (G.obj X.1) Y.1
    have he : i ≫ enrichedAdjunctionHom adj (G.obj X.1) Y.1 = G.map _ _ := by
      rw [enrichedAdjunctionHom, ← Category.assoc, enriched_map_whisker_right,
        Category.assoc]
      change G.map X.1 Y.1 ≫ (eHomWhiskerRight V ((enrichedUnderlying G).map c) (G.obj Y.1) ≫
        eHomWhiskerRight V (adj.unit.app ((enrichedUnderlying G).obj X.1)) (G.obj Y.1)) = _
      rw [← eHomWhiskerRight_comp]
      have htri := adj.right_triangle_components X.1
      change adj.unit.app ((enrichedUnderlying G).obj X.1) ≫ (enrichedUnderlying G).map c = _ at htri
      rw [htri]
      change G.map X.1 Y.1 ≫ eHomWhiskerRight V (𝟙 (G.obj X.1)) (G.obj Y.1) = _
      simp
    rw [← he]
    infer_instance
  · intro X
    let := leftCofibrant q X.1
    let Z := FibrantObject.HoCat.resolutionObj (F.obj X.1)
    let i := FibrantObject.HoCat.iResolutionObj (F.obj X.1)
    let : IsCofibrant Z := isCofibrant_of_cofibration i
    let Y := BifibrantObject.mk Z
    refine ⟨Y, ?_⟩
    let j := adj.homEquiv X.1 Z i
    have hj : WeakEquivalence j := (hc X.1 Z _).2 (by
      change WeakEquivalence ((adj.homEquiv X.1 Z).symm (adj.homEquiv X.1 Z i))
      simpa only [Equiv.symm_apply_apply] using (inferInstance : WeakEquivalence i))
    let : IsIso ((Q[C]).map j) := (weakEquivalence_iff_localization_isIso _).1 hj
    exact ⟨(asIso ((Q[C]).map j)).symm⟩


private noncomputable def unitLocalizedHomEquiv (X Y : C) [IsCofibrant X] [IsFibrant Y]
    [IsCofibrant (𝟙_ V)] :
    ((Q[C]).obj X ⟶ (Q[C]).obj Y) ≃ ((Q[V]).obj (𝟙_ V) ⟶ (Q[V]).obj (X ⟶[V] Y)) :=
  (Iso.homCongr ((Q[C]).mapIso (M.unitIso.app X)).symm (Iso.refl _)).trans
    (localizedHomEquiv (M.tensorHomQuillen X) _ Y)

private theorem unitLocalizedHomEquiv_map {X Y : C} [IsCofibrant X] [IsFibrant Y]
    [IsCofibrant (𝟙_ V)] (f : X ⟶ Y) :
    unitLocalizedHomEquiv M X Y ((Q[C]).map f) = (Q[V]).map (eHomEquiv V f) := by
  change localizedHomEquiv (M.tensorHomQuillen X) (𝟙_ V) Y
    ((Q[C]).map (M.unitIso.hom.app X) ≫ (Q[C]).map f ≫ 𝟙 _) = _
  rw [Category.comp_id, ← Functor.map_comp]
  exact (localizedHomEquiv_map (M.tensorHomQuillen X)
      (X := 𝟙_ V) (Y := Y) (M.unitIso.hom.app X ≫ f)).trans
    (congrArg ((Q[V]).map) (M.unit_homEquiv f))

include M N q allCofibrant unitCofibrant in
private theorem rightDerived_bijective_on_bifibrants
    (h : IsBifibrantEnrichedWeakEquivalence (V := V) (G := G))
    (X Y : BifibrantObject D) :
    Function.Bijective (q.rightDerived.map :
      ((Q[D]).obj X.1 ⟶ (Q[D]).obj Y.1) →
      (q.rightDerived.obj ((Q[D]).obj X.1) ⟶ q.rightDerived.obj ((Q[D]).obj Y.1))) := by
  let : IsCofibrant (𝟙_ V) := unitCofibrant
  let : IsCofibrant (G.obj X.1) := allCofibrant _
  let : IsFibrant (G.obj Y.1) := rightFibrant q Y.1
  let : IsIso ((Q[V]).map (G.map X.1 Y.1)) :=
    (weakEquivalence_iff_localization_isIso _).1 (h.1 X Y)
  let e := (((unitLocalizedHomEquiv N X.1 Y.1).trans
    (Iso.homCongr (Iso.refl _) (asIso ((Q[V]).map (G.map X.1 Y.1))))).trans
      (unitLocalizedHomEquiv M (G.obj X.1) (G.obj Y.1)).symm).trans
        (Iso.homCongr (asIso (q.rightComparison.app X.1)) (asIso (q.rightComparison.app Y.1)))
  suffices eq : (q.rightDerived.map :
      ((Q[D]).obj X.1 ⟶ (Q[D]).obj Y.1) →
      (q.rightDerived.obj ((Q[D]).obj X.1) ⟶ q.rightDerived.obj ((Q[D]).obj Y.1))) = e from
    eq ▸ e.bijective
  funext f
  obtain ⟨k, rfl⟩ := map_surjective_of_isLocalization (Q[D]) X.1 Y.1 f
  simp only [e, Equiv.trans_apply, unitLocalizedHomEquiv_map, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, asIso_hom, ← Functor.map_comp]
  rw [← enrichedUnderlying_map, ← unitLocalizedHomEquiv_map, Equiv.symm_apply_apply]
  have hn := q.rightComparison.naturality k
  change (Q[C]).map ((enrichedUnderlying G).map k) ≫ q.rightComparison.app Y.1 =
    q.rightComparison.app X.1 ≫ q.rightDerived.map ((Q[D]).map k) at hn
  rw [hn]
  simp

private noncomputable def bifibrantCoverIso {A : Type u₁} [Category.{v₁} A] [ModelCategory A]
    (X : (weakEquivalences A).Localization) :
    Σ Y : BifibrantObject A, (Q[A]).obj Y.1 ≅ X := by
  let W := (Q[A]).objPreimage X
  let C := CofibrantObject.HoCat.resolutionObj W
  let Z := FibrantObject.HoCat.resolutionObj C
  let p := CofibrantObject.HoCat.pResolutionObj W
  let i := FibrantObject.HoCat.iResolutionObj C
  let : IsCofibrant Z := isCofibrant_of_cofibration i
  let : IsIso ((Q[A]).map p) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  let : IsIso ((Q[A]).map i) :=
    (weakEquivalence_iff_localization_isIso _).1 inferInstance
  exact ⟨BifibrantObject.mk Z, (asIso ((Q[A]).map i)).symm ≪≫
    asIso ((Q[A]).map p) ≪≫ (Q[A]).objObjPreimageIso X⟩

include M N q allCofibrant unitCofibrant in
private theorem quillen_of_enrichedWE
    (h : IsBifibrantEnrichedWeakEquivalence (V := V) (G := G)) :
    q.WeakEquivalenceCriterion := by
  apply q.right_isEquivalence_iff_criterion.1
  have map_bijective {X Y : (weakEquivalences D).Localization} :
      Function.Bijective (q.rightDerived.map : (X ⟶ Y) → _) := by
    let x := bifibrantCoverIso X
    let y := bifibrantCoverIso Y
    let e := ((Iso.homCongr x.2.symm y.2.symm).trans
      (Equiv.ofBijective _ (rightDerived_bijective_on_bifibrants M adj N q unitCofibrant
        allCofibrant h x.1 y.1))).trans
          (Iso.homCongr (q.rightDerived.mapIso x.2) (q.rightDerived.mapIso y.2))
    suffices eq : (q.rightDerived.map : (X ⟶ Y) → _) = e from eq ▸ e.bijective
    funext f
    simp [e, Iso.homCongr, Functor.map_comp, Category.assoc]
  refine ⟨⟨fun {_ _} => (map_bijective.1)⟩, ⟨fun {_ _} => (map_bijective.2)⟩, ⟨?_⟩⟩
  intro X
  let x := bifibrantCoverIso X
  obtain ⟨Y, ⟨e⟩⟩ := h.2 x.1
  exact ⟨(Q[D]).obj Y.1, ⟨(asIso (q.rightComparison.app Y.1)).symm ≪≫ e ≪≫ x.2⟩⟩

/-- The corrected HTT Proposition A.3.1.10. The weak equivalence condition
uses the actual mate from the left adjoint of a tensor to the tensor of
its left-adjoint value, as recorded in Hub #2938. -/
theorem quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence
    (unitCofibrant : IsCofibrant (𝟙_ V)) (allCofibrant : ∀ X : C, IsCofibrant X)
    (mateWE : ∀ (X : C) (S : V) [IsCofibrant X] [IsCofibrant S],
      WeakEquivalence (enrichedTensorMate M adj N X S)) :
    q.WeakEquivalenceCriterion ↔ IsBifibrantEnrichedWeakEquivalence (V := V) (G := G) :=
  ⟨enrichedWE_of_quillen M adj N q allCofibrant mateWE,
    quillen_of_enrichedWE M adj N q unitCofibrant allCofibrant⟩

end HigherToposTheory
