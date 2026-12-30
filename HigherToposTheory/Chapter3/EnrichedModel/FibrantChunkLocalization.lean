module

public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedHomotopyInverse
public import HigherToposTheory.Chapter3.EnrichedModel.ChunkPathCategory

/-!
# The fibrant part of a chunk, localized at its weak equivalences

[HTT Lemma A.3.6.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=922), April 2017,
printed p. 904. Let `S` be an excellent model category, `A` an `S`-enriched model category and
`U ⊆ A` a chunk. Let `U_f ⊆ U` be the full subcategory of objects fibrant in `A` and `W` the
collection of weak equivalences of `A` between them. Then `U° ⟶ U_f ⟶ U_f[W⁻¹]` is a weak
equivalence of `S`-enriched categories
(`IsExcellentModelCategory.weakEquivalence_bifibrantChunk_toFibrantLocalization`).

As in the printed statement, `U` is small (so that `U_f` and `U°` are objects of `Cat_S`); here
this is the hypothesis `Small.{w} U.FullSubcategory`, and the two categories are the small models
`smallModel S _` with the original mapping objects. Combinatoriality of `A` is not used. The
family `W` consists of the morphisms `[1]_S ⟶ U_f` whose underlying morphism of `A` is a weak
equivalence (`chunkWeakEquivalences`).

The printed proof inverts, in the cylinder `U_f ⊗ [1]_S`, the morphisms `e ⊗ id` for the
equivalences `e` of `U_f`. As noted in Hub issue 3707, these must be the weak equivalences of `A`:
an objectwise trivial fibration of diagrams need not be an equivalence of `U_f`. The proof here
follows the corrected argument and avoids Lemma A.3.5.14:

* The functorial factorization of a chunk for the empty family
  (Definition A.3.4.1(b) with `n = 0`) is an enriched functor on constant one-object families.
  It gives an enriched cofibrant replacement `Q : U_f ⟶ U°` and a unit-graded transformation
  `ε : Q ⟶ 1` whose components are trivial fibrations (`chunkCofibrantReplacement`,
  `chunkCofibrantReplacementCounit`).
* By the naturality of `ε` and two-out-of-three, `Q` preserves weak equivalences.
* Weak equivalences between bifibrant objects are equivalences of `U°`
  (`isIso_localizedBifibrantHom`).
* The abstract argument (`IsExcellentModelCategory.weakEquivalence_comp_toEnrichedLocalization`)
  then applies, with the mapping cylinder of the identity in place of `U_f ⊗ [1]_S`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open CategoryTheory.Enriched.FunctorCategory
open HigherToposTheory.EnrichedChunk
open scoped HigherToposTheory.EnrichedChunk

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u a b

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

/-! ### Unit-graded transformations -/

section UnitGraded

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem rightUnitor_inv_comp_tensorHom_comp {T H K L Z : V} (c : T ⟶ H) (m : H ⟶ K)
    (a : 𝟙_ V ⟶ L) (e : K ⊗ L ⟶ Z) :
    (ρ_ T).inv ≫ ((c ≫ m) ⊗ₘ a) ≫ e = c ≫ (ρ_ H).inv ≫ (m ⊗ₘ a) ≫ e := by
  simp only [tensorHom_def, comp_whiskerRight, Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]

theorem leftUnitor_inv_comp_tensorHom_comp {T H K L Z : V} (c : T ⟶ H) (m : H ⟶ K)
    (a : 𝟙_ V ⟶ L) (e : L ⊗ K ⟶ Z) :
    (λ_ T).inv ≫ (a ⊗ₘ (c ≫ m)) ≫ e = c ≫ (λ_ H).inv ≫ (a ⊗ₘ m) ≫ e := by
  simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← leftUnitor_inv_naturality_assoc]

/-- The component of a unit-graded transformation, as a morphism out of the unit of `V`. -/
abbrev unitApp {C : Type a} {D : Type b} [EnrichedCategory V C] [EnrichedCategory V D]
    {F G : EnrichedFunctor V C D} (α : GradedNatTrans (𝟙_ (Center V)) F G) (X : C) :
    𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X) :=
  α.app X

/-- The naturality of a unit-graded transformation, without the braiding. -/
theorem unitGradedNatTrans_naturality {C : Type a} {D : Type b} [EnrichedCategory V C]
    [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (α : GradedNatTrans (𝟙_ (Center V)) F G) (X Y : C) :
    (ρ_ _).inv ≫ (F.map X Y ⊗ₘ unitApp α Y) ≫ eComp V _ _ _ =
      (λ_ _).inv ≫ (unitApp α X ⊗ₘ G.map X Y) ≫ eComp V _ _ _ := by
  have h := congrArg ((λ_ (X ⟶[V] Y)).inv ≫ ·) (α.naturality X Y)
  simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc] at h
  exact h

/-- A unit-graded transformation from components satisfying the naturality condition without
the braiding. -/
def unitGradedNatTrans {C : Type a} {D : Type b} [EnrichedCategory V C]
    [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (app : ∀ X, 𝟙_ V ⟶ (F.obj X ⟶[V] G.obj X))
    (nat : ∀ X Y, (ρ_ _).inv ≫ (F.map X Y ⊗ₘ app Y) ≫ eComp V _ _ _ =
      (λ_ _).inv ≫ (app X ⊗ₘ G.map X Y) ≫ eComp V _ _ _) :
    GradedNatTrans (𝟙_ (Center V)) F G where
  app := app
  naturality X Y := by
    rw [← cancel_epi (λ_ (X ⟶[V] Y)).inv]
    simp only [Center.tensorUnit_β, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact nat X Y

/-- The underlying naturality square of a unit-graded transformation of enriched functors
between full subcategories of an enriched ordinary category. -/
theorem unitGradedNatTrans_ordinary_naturality {A : Type a} [Category.{w} A]
    [EnrichedOrdinaryCategory V A] {P R : ObjectProperty A}
    {F G : EnrichedFunctor V P.FullSubcategory R.FullSubcategory}
    (α : GradedNatTrans (𝟙_ (Center V)) F G) {X Y : P.FullSubcategory} (f : X.obj ⟶ Y.obj) :
    (eHomEquiv V (C := A)).symm (eHomEquiv V (C := A) f ≫ F.map X Y) ≫
        (eHomEquiv V (C := A)).symm (unitApp α Y) =
      (eHomEquiv V (C := A)).symm (unitApp α X) ≫
        (eHomEquiv V (C := A)).symm (eHomEquiv V (C := A) f ≫ G.map X Y) := by
  apply (eHomEquiv V (C := A)).injective
  rw [eHomEquiv_comp, eHomEquiv_comp]
  simp only [Equiv.apply_symm_apply]
  have h := unitGradedNatTrans_naturality α X Y
  rw [unitors_inv_equal, rightUnitor_inv_comp_tensorHom_comp, ← unitors_inv_equal,
    leftUnitor_inv_comp_tensorHom_comp]
  erw [h]
  rfl

end UnitGraded

/-! ### Transformations of small models -/

section SmallModel

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {B : Type a} [EnrichedCategory V B] [Small.{w} B]

omit [Small.{w} B] in
private theorem smallNatTrans_aux {F G : EnrichedFunctor V B B}
    (α : GradedNatTrans (𝟙_ (Center V)) F G) (x y : B) {fx fy gx gy : B}
    (hfx : F.obj x = fx) (hfy : F.obj y = fy) (hgx : G.obj x = gx) (hgy : G.obj y = gy) :
    (ρ_ _).inv ≫ ((F.map x y ≫ eqToHom (by rw [hfx, hfy])) ⊗ₘ
        (unitApp α y ≫ eqToHom (by rw [hfy, hgy]))) ≫ eComp V fx fy gy =
      (λ_ _).inv ≫ ((unitApp α x ≫ eqToHom (by rw [hfx, hgx])) ⊗ₘ
        (G.map x y ≫ eqToHom (by rw [hgx, hgy]))) ≫ eComp V fx gx gy := by
  subst hfx hfy hgx hgy
  simpa only [eqToHom_refl, Category.comp_id] using unitGradedNatTrans_naturality α x y

/-- A unit-graded transformation of endofunctors, transported to the small model. Its target is
written as the composite with the identity, as needed for `identityCylinderDesc`. -/
def smallNatTrans {F G : EnrichedFunctor V B B} (α : GradedNatTrans (𝟙_ (Center V)) F G) :
    GradedNatTrans (𝟙_ (Center V)) (smallMap F)
      ((𝟙 (smallModel V B) : smallModel V B ⟶ smallModel V B).comp V (smallMap G)) :=
  unitGradedNatTrans
    (fun X ↦ α.app (originalObject V B X) ≫
      eqToHom (congrArg₂ (fun p q : B ↦ p ⟶[V] q) ((equivShrink B).symm_apply_apply _).symm
        ((equivShrink B).symm_apply_apply _).symm))
    (fun X Y ↦ by
      have h := smallNatTrans_aux α (originalObject V B X) (originalObject V B Y)
        ((equivShrink B).symm_apply_apply (F.obj (originalObject V B X))).symm
        ((equivShrink B).symm_apply_apply (F.obj (originalObject V B Y))).symm
        ((equivShrink B).symm_apply_apply (G.obj (originalObject V B X))).symm
        ((equivShrink B).symm_apply_apply (G.obj (originalObject V B Y))).symm
      change _ = (λ_ _).inv ≫ (_ ⊗ₘ (𝟙 _ ≫ _)) ≫ _
      rw [Category.id_comp]
      exact h)

theorem smallNatTrans_app {F G : EnrichedFunctor V B B}
    (α : GradedNatTrans (𝟙_ (Center V)) F G) (X : smallModel V B) :
    (smallNatTrans α).app X = α.app (originalObject V B X) ≫
      eqToHom (congrArg₂ (fun p q : B ↦ p ⟶[V] q) ((equivShrink B).symm_apply_apply _).symm
        ((equivShrink B).symm_apply_apply _).symm) :=
  rfl

end SmallModel

/-! ### The cofibrant replacement functor of a chunk -/

section Replacement

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasLimitsOfSize.{0, 0} S]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]

/-- The full subcategory of objects of `P` which are fibrant. -/
abbrev fibrantPart [ModelCategory A] (P : ObjectProperty A) : ObjectProperty A :=
  fun X ↦ P X ∧ IsFibrant X

variable (S) in
/-- Constant families: the enriched functor sending an object of a full subcategory `R ≤ P` to
the constant `J`-indexed family at it. This generalizes `constFamily`, which is defined on the
bifibrant part only. On mapping objects it is the map into the end with all
components the identity. -/
def constFamilyOf (J : Type) [SmallCategory J] {P R : ObjectProperty A} (hRP : R ≤ P) :
    EnrichedFunctor S R.FullSubcategory (Families P J) where
  obj X := ⟨(Functor.const J).obj X.obj, fun _ ↦ hRP _ X.property⟩
  map X Y := (end_.lift (fun _ ↦ 𝟙 (X.obj ⟶[S] Y.obj)) (fun i j g ↦ by simp) :
    (X.obj ⟶[S] Y.obj) ⟶ enrichedHom S ((Functor.const J).obj X.obj) ((Functor.const J).obj Y.obj))
  map_id X := by
    apply end_.hom_ext
    intro j
    change _ = Enriched.FunctorCategory.enrichedId S _ ≫ _
    simp only [Category.assoc, end_.lift_π, Enriched.FunctorCategory.enrichedId_π]
    exact Category.comp_id (eId S X.obj)
  map_comp X Y Z := by
    apply end_.hom_ext
    intro j
    simp only [Category.assoc]
    erw [Enriched.FunctorCategory.enrichedComp_π]
    simp only [end_.lift_π, tensorHom_comp_tensorHom_assoc]
    exact (Category.comp_id (eComp S X.obj Y.obj Z.obj)).trans
      (by erw [tensorHom_id, id_whiskerRight, Category.id_comp]; rfl)

@[simp]
theorem constFamilyOf_map_evaluation (J : Type) [SmallCategory J] {P R : ObjectProperty A}
    (hRP : R ≤ P) (X Y : R.FullSubcategory) (j : J) :
    (constFamilyOf S J hRP).map X Y ≫ (evaluation S P j).map _ _ = 𝟙 _ := by
  dsimp only [constFamilyOf, EnrichedChunk.evaluation]
  exact end_.lift_π _ _ j

variable [ModelCategory A] {U : ObjectProperty A}

/-- The inclusion of the bifibrant part in the fibrant part, the identity on mapping objects. -/
def bifibrantToFibrant (U : ObjectProperty A) :
    EnrichedFunctor S (bifibrantPart U).FullSubcategory (fibrantPart U).FullSubcategory where
  obj X := ⟨X.obj, X.property.1, X.property.2.2⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp X Y Z := by
    change eComp S X.obj Y.obj Z.obj ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp S X.obj Y.obj Z.obj
    rw [id_tensorHom_id, Category.comp_id, Category.id_comp]

omit [HasLimitsOfSize.{0, 0} S] in
theorem bifibrantToFibrant_map (X Y : (bifibrantPart U).FullSubcategory) :
    (bifibrantToFibrant (S := S) U).map X Y = 𝟙 _ :=
  rfl

variable (S) in
/-- The constant one-object family at an object of the fibrant part, as an input of the
factorization of Definition A.3.4.1(b) for the empty family. -/
abbrev emptyCofan (X : (fibrantPart U).FullSubcategory) : Families U (CofanShape 0) :=
  (constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).obj X

/-- HTT Definition A.3.4.1(b) for the empty family: an enriched cofibrant replacement functor
`U_f ⟶ U°`. -/
def chunkCofibrantReplacement (K : CofanFactorization S U 0) :
    EnrichedFunctor S (fibrantPart U).FullSubcategory (bifibrantPart U).FullSubcategory where
  obj X := ⟨K.middle.obj (emptyCofan S X), K.middle_mem _, by
      let D₀ := emptyCofan S X
      let hInit : IsInitial (∐ fun i : Fin 0 ↦ D₀.obj.obj (WithTerminal.of (Discrete.mk i))) :=
        IsInitial.ofUniqueHom (fun Y ↦ Sigma.desc (fun j ↦ Fin.elim0 j))
          (fun _ _ ↦ Sigma.hom_ext _ _ (fun j ↦ Fin.elim0 j))
      exact (isCofibrant_iff_of_isInitial _ hInit).2 ((cofibration_iff _).2 (K.cofibration D₀)),
    by
      let D₀ := emptyCofan S X
      have : IsFibrant ((EnrichedChunk.evaluation S U WithTerminal.star).obj D₀) := X.property.2
      have : Fibration (K.right.component S D₀) :=
        ((mem_trivialFibrations_iff _).1 (K.trivialFibration D₀)).1
      exact isFibrant_of_fibration (K.right.component S D₀)⟩
  map X Y := (constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).map X Y ≫ K.middle.map _ _
  map_id X := ((constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).comp S K.middle).map_id X
  map_comp X Y Z :=
    ((constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).comp S K.middle).map_comp X Y Z

theorem chunkCofibrantReplacement_map (K : CofanFactorization S U 0)
    (X Y : (fibrantPart U).FullSubcategory) :
    (chunkCofibrantReplacement K).map X Y =
      (constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).map X Y ≫ K.middle.map _ _ :=
  rfl

/-- The counit `Q ⟶ 1` of the cofibrant replacement, from the right leg of the factorization. -/
def chunkCofibrantReplacementCounit (K : CofanFactorization S U 0) :
    GradedNatTrans (𝟙_ (Center S)) ((chunkCofibrantReplacement K).comp S (bifibrantToFibrant U))
      (EnrichedFunctor.id S (fibrantPart U).FullSubcategory) :=
  unitGradedNatTrans (fun X ↦ K.right.app (emptyCofan S X)) (fun X Y ↦ by
    let c := (constFamilyOf S (CofanShape 0) (fun _ h ↦ h.1)).map X Y
    let aX : 𝟙_ S ⟶ _ := unitApp K.right (emptyCofan S X)
    let aY : 𝟙_ S ⟶ _ := unitApp K.right (emptyCofan S Y)
    have h := unitGradedNatTrans_naturality K.right (emptyCofan S X) (emptyCofan S Y)
    have hc : c ≫ (evaluation S U WithTerminal.star).map (emptyCofan S X) (emptyCofan S Y) =
        𝟙 _ := constFamilyOf_map_evaluation _ _ X Y _
    rw [EnrichedFunctor.comp_map, bifibrantToFibrant_map, Category.comp_id,
      chunkCofibrantReplacement_map, EnrichedFunctor.id_map]
    change (ρ_ _).inv ≫ ((c ≫ K.middle.map _ _) ⊗ₘ aY) ≫ eComp S _ _ _ =
      (λ_ _).inv ≫ (aX ⊗ₘ 𝟙 _) ≫ eComp S _ _ _
    calc (ρ_ _).inv ≫ ((c ≫ K.middle.map _ _) ⊗ₘ aY) ≫ eComp S _ _ _
        = c ≫ (ρ_ _).inv ≫ (K.middle.map _ _ ⊗ₘ aY) ≫ eComp S _ _ _ :=
          rightUnitor_inv_comp_tensorHom_comp _ _ _ _
      _ = c ≫ (λ_ _).inv ≫ (aX ⊗ₘ (evaluation S U WithTerminal.star).map _ _) ≫
            eComp S _ _ _ := by
          erw [h]
      _ = (λ_ _).inv ≫ (aX ⊗ₘ (c ≫ (evaluation S U WithTerminal.star).map _ _)) ≫
            eComp S _ _ _ := (leftUnitor_inv_comp_tensorHom_comp _ _ _ _).symm
      _ = (λ_ _).inv ≫ (aX ⊗ₘ 𝟙 _) ≫ eComp S _ _ _ := by
          rw [hc]
          rfl)

theorem trivialFibration_chunkCofibrantReplacementCounit (K : CofanFactorization S U 0)
    (X : (fibrantPart U).FullSubcategory) :
    trivialFibrations A ((eHomEquiv S (C := A)).symm
      ((chunkCofibrantReplacementCounit K).app X)) :=
  K.trivialFibration (emptyCofan S X)

/-- The counit restricted to the bifibrant part: a transformation `I ≫ Q ⟶ 1` of
endofunctors of `U°`. -/
def chunkCofibrantReplacementCounitBifibrant (K : CofanFactorization S U 0) :
    GradedNatTrans (𝟙_ (Center S)) ((bifibrantToFibrant (S := S) U).comp S (chunkCofibrantReplacement K))
      (EnrichedFunctor.id S (bifibrantPart U).FullSubcategory) :=
  unitGradedNatTrans (fun X ↦ (chunkCofibrantReplacementCounit K).app
      ((bifibrantToFibrant (S := S) U).obj X))
    (fun X Y ↦ by
      have h := unitGradedNatTrans_naturality (chunkCofibrantReplacementCounit K)
        ((bifibrantToFibrant (S := S) U).obj X) ((bifibrantToFibrant (S := S) U).obj Y)
      rw [EnrichedFunctor.comp_map, bifibrantToFibrant_map (S := S), Category.comp_id] at h
      rw [EnrichedFunctor.comp_map, bifibrantToFibrant_map (S := S), Category.id_comp]
      exact h)

end Replacement

/-! ### Underlying morphisms of the small models -/

section Arrows

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasInitial S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A]

/-- The underlying morphism of `A` of a morphism `[1]_S ⟶ U` of the small model of a full
subcategory `U`. -/
def smallModelArrow {P : ObjectProperty A} [Small.{w} P.FullSubcategory]
    (φ : walkingArrow (𝟙_ S) ⟶ smallModel S P.FullSubcategory) :
    (originalObject S _ (φ.obj WalkingArrow.Obj.source)).obj ⟶
      (originalObject S _ (φ.obj WalkingArrow.Obj.target)).obj :=
  (eHomEquiv S (C := A)).symm (φ.map WalkingArrow.Obj.source WalkingArrow.Obj.target)

omit [HasInitial S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
theorem mem_transport_iff (W : MorphismProperty A) {P : ObjectProperty A}
    {X X' Y Y' : P.FullSubcategory} (hX : X = X') (hY : Y = Y')
    (g : 𝟙_ S ⟶ (X.obj ⟶[S] Y.obj)) :
    W ((eHomEquiv S (C := A)).symm (g ≫ eqToHom (by rw [hX, hY]) :
      𝟙_ S ⟶ (X'.obj ⟶[S] Y'.obj))) ↔ W ((eHomEquiv S (C := A)).symm g) := by
  subst hX hY
  simp

omit [HasInitial S] [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)] in
theorem mem_transport_comp_iff (W : MorphismProperty A) {P : ObjectProperty A}
    {X X' Y Y' : P.FullSubcategory} (hX : X = X') (hY : Y = Y') {T : S}
    (g : 𝟙_ S ⟶ T) (k : T ⟶ (X.obj ⟶[S] Y.obj)) :
    W ((eHomEquiv S (C := A)).symm (g ≫ k ≫ eqToHom (by rw [hX, hY]) :
      𝟙_ S ⟶ (X'.obj ⟶[S] Y'.obj))) ↔ W ((eHomEquiv S (C := A)).symm (g ≫ k)) := by
  subst hX hY
  simp

end Arrows

/-! ### Equivalences of the bifibrant part -/

section Bifibrant

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [HasInitial S] [ModelCategory S]
  [(weakEquivalences S).IsMonoidal]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

/-- A morphism `[1]_S ⟶ U°` of the small model of the bifibrant part whose underlying morphism
is a weak equivalence of `A` is an equivalence. -/
theorem isIso_localizedClassifiedEdge_bifibrant (M : EnrichedModelTensors S A)
    [IsCofibrant (𝟙_ S)] {U : ObjectProperty A} [Small.{w} (bifibrantPart U).FullSubcategory]
    (φ : walkingArrow (𝟙_ S) ⟶ smallModel S (bifibrantPart U).FullSubcategory)
    (hφ : weakEquivalences A (smallModelArrow φ)) :
    IsIso (localizedClassifiedEdge φ) := by
  let G' := toOriginal S (bifibrantPart U).FullSubcategory
  have hG : ∀ a b, IsIso ((LeanFormalizations.Quasicategories.enrichedFunctorTransport
      (homotopyBase S) G').map a b) := fun a b ↦ by
    change IsIso ((homotopyBase S).map (𝟙 _))
    rw [(homotopyBase S).map_id]
    infer_instance
  let ff := underlyingFullyFaithful
    (LeanFormalizations.Quasicategories.enrichedFunctorTransport (homotopyBase S) G') hG
  have : IsIso ((LeanFormalizations.Quasicategories.enrichedFunctorTransport
      (homotopyBase S) G').forget.map (localizedClassifiedEdge φ)) := by
    have h := isIso_localizedBifibrantHom S M (smallModelArrow φ) hφ
    rw [smallModelArrow, Equiv.apply_symm_apply] at h
    have hm : G'.map (φ.obj WalkingArrow.Obj.source) (φ.obj WalkingArrow.Obj.target) = 𝟙 _ := rfl
    have e : (LeanFormalizations.Quasicategories.enrichedFunctorTransport
        (homotopyBase S) G').forget.map (localizedClassifiedEdge φ) =
        ForgetEnrichment.homOf _ ((Functor.LaxMonoidal.ε (homotopyBase S) ≫ (homotopyBase S).map
          (φ.map WalkingArrow.Obj.source WalkingArrow.Obj.target)) ≫
          (homotopyBase S).map (G'.map _ _)) := rfl
    rw [e, hm, (homotopyBase S).map_id, Category.comp_id]
    exact h
  exact ff.isIso_of_isIso_map _

end Bifibrant

/-! ### HTT Lemma A.3.6.17 -/

section Lemma

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] [MonoidalClosed S]
  [SymmetricCategory S] [ModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal]
  {A : Type a} [Category.{w} A] [EnrichedOrdinaryCategory S A] [ModelCategory A]

instance small_fibrantPart (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    Small.{w} (fibrantPart U).FullSubcategory :=
  small_of_injective (f := fun X : (fibrantPart U).FullSubcategory ↦
      (⟨X.obj, X.property.1⟩ : U.FullSubcategory))
    fun _ _ h ↦ ObjectProperty.FullSubcategory.ext
      (congrArg (fun Z : U.FullSubcategory ↦ Z.obj) h :)

instance small_bifibrantPart (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    Small.{w} (bifibrantPart U).FullSubcategory :=
  small_of_injective (f := fun X : (bifibrantPart U).FullSubcategory ↦
      (⟨X.obj, X.property.1⟩ : U.FullSubcategory))
    fun _ _ h ↦ ObjectProperty.FullSubcategory.ext
      (congrArg (fun Z : U.FullSubcategory ↦ Z.obj) h :)

variable (S) in
/-- The enriched category `U_f` of the objects of `U` fibrant in `A`, as an object of `Cat_S`. -/
abbrev fibrantChunk (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    EnrichedCat.{w, u, w} S :=
  smallModel S (fibrantPart U).FullSubcategory

variable (S) in
/-- The enriched category `U°` of the bifibrant objects of `U`, as an object of `Cat_S`. -/
abbrev bifibrantChunk (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    EnrichedCat.{w, u, w} S :=
  smallModel S (bifibrantPart U).FullSubcategory

variable (S) in
/-- The inclusion `U° ⟶ U_f`. -/
def bifibrantChunkInclusion (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    bifibrantChunk S U ⟶ fibrantChunk S U :=
  smallMap (bifibrantToFibrant U)

variable (S) in
/-- The weak equivalences of `U_f`: the morphisms `[1]_S ⟶ U_f` whose underlying morphism is a
weak equivalence of `A`. -/
def chunkWeakEquivalences (U : ObjectProperty A) [Small.{w} U.FullSubcategory] : Type w :=
  {φ : walkingArrow (𝟙_ S) ⟶ fibrantChunk S U // weakEquivalences A (smallModelArrow φ)}

/-- The weak equivalences of `U°`. -/
private def bifibrantWeakEquivalences (U : ObjectProperty A) [Small.{w} U.FullSubcategory] :
    Type w :=
  {φ : walkingArrow (𝟙_ S) ⟶ bifibrantChunk S U // weakEquivalences A (smallModelArrow φ)}

/-- **HTT Lemma A.3.6.17.** Let `S` be an excellent model category, `A` an `S`-enriched model
category and `U ⊆ A` a small chunk. Let `U_f` be the full subcategory of objects of `U` fibrant in
`A` and `W` the weak equivalences of `A` between them. Then `U° ⟶ U_f[W⁻¹]` is a weak equivalence
of `S`-enriched categories, for every choice `[1]_S ⟶ E ⟶ [1]~_S` of the attachment defining
the localization (Notation A.3.5.1). -/
theorem IsExcellentModelCategory.weakEquivalence_bifibrantChunk_toFibrantLocalization
    (h : IsExcellentModelCategory S) (M : EnrichedModelTensors S A) {U : ObjectProperty A}
    (hU : IsChunk S U) [Small.{w} U.FullSubcategory] :
    letI := h.enrichedModel
    ∀ {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
      (e : E ⟶ walkingIsomorphism S) (_ : i ≫ e = walkingArrowToIsomorphism S)
      [Cofibration i] [WeakEquivalence e],
      WeakEquivalence (bifibrantChunkInclusion S U ≫
        toEnrichedLocalization i (fun w : chunkWeakEquivalences S U ↦ w.1)) := by
  let := h.enrichedModel
  intro E i e he _ _
  have : IsCofibrant (𝟙_ S) := h.allCofibrant _
  let K := (hU.cofan 0).some
  let I0 := bifibrantToFibrant (S := S) U
  let Q0 := chunkCofibrantReplacement K
  let ε := chunkCofibrantReplacementCounit K
  let I : bifibrantChunk S U ⟶ fibrantChunk S U := smallMap I0
  let Q : fibrantChunk S U ⟶ bifibrantChunk S U := smallMap Q0
  -- `Q` preserves weak equivalences.
  have hQw : ∀ {X Y : (fibrantPart U).FullSubcategory} (g : 𝟙_ S ⟶ (X.obj ⟶[S] Y.obj)),
      weakEquivalences A ((eHomEquiv S (C := A)).symm g) →
        weakEquivalences A ((eHomEquiv S (C := A)).symm (g ≫ Q0.map X Y)) := by
    intro X Y g hg
    have hn := unitGradedNatTrans_ordinary_naturality ε ((eHomEquiv S (C := A)).symm g)
    rw [Equiv.apply_symm_apply] at hn
    have e₁ : g ≫ ((chunkCofibrantReplacement K).comp S (bifibrantToFibrant U)).map X Y =
        g ≫ Q0.map X Y := congrArg (g ≫ ·) (Category.comp_id _)
    have e₂ : g ≫ (EnrichedFunctor.id S (fibrantPart U).FullSubcategory).map X Y = g :=
      Category.comp_id g
    rw [e₁, e₂] at hn
    have hεX := (mem_trivialFibrations_iff _).1 (trivialFibration_chunkCofibrantReplacementCounit
      K X)
    have hεY := (mem_trivialFibrations_iff _).1 (trivialFibration_chunkCofibrantReplacementCounit
      K Y)
    refine (weakEquivalences A).of_postcomp _ ((eHomEquiv S (C := A)).symm (unitApp ε Y))
      ((weakEquivalence_iff _).1 hεY.2) ?_
    have hc : weakEquivalences A ((eHomEquiv S (C := A)).symm (unitApp ε X) ≫
        (eHomEquiv S (C := A)).symm g) :=
      (weakEquivalences A).comp_mem _ _ ((weakEquivalence_iff _).1 hεX.2) hg
    exact (congrArg (fun f ↦ weakEquivalences A f) hn).mpr hc
  refine h.weakEquivalence_comp_toEnrichedLocalization i e he
    (fun w : chunkWeakEquivalences S U ↦ w.1) (fun w : bifibrantWeakEquivalences U ↦ w.1) I Q
    (fun w ↦ ⟨w.1 ≫ I, ?_⟩) (fun _ ↦ rfl) (fun w ↦ ⟨w.1 ≫ Q, ?_⟩) (fun _ ↦ rfl)
    (smallMap (Q0.comp S I0)) (smallMap (EnrichedFunctor.id S _)) (smallMap_comp Q0 I0)
    smallMap_id (smallNatTrans ε) (fun c ↦ ⟨⟨_, ?_⟩, rfl⟩)
    (smallMap (I0.comp S Q0)) (smallMap (EnrichedFunctor.id S _)) (smallMap_comp I0 Q0)
    smallMap_id (smallNatTrans (chunkCofibrantReplacementCounitBifibrant K))
    (fun d ↦ ⟨⟨_, ?_⟩, rfl⟩)
    (fun w ↦ isIso_localizedClassifiedEdge_bifibrant M w.1 w.2)
  · -- `I` preserves weak equivalences.
    refine (mem_transport_comp_iff (weakEquivalences A) ((equivShrink _).symm_apply_apply _).symm
      ((equivShrink _).symm_apply_apply _).symm
      (w.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target) (I0.map _ _)).2 ?_
    simp only [I0, bifibrantToFibrant_map]
    erw [Category.comp_id]
    exact w.2
  · -- `Q` preserves weak equivalences.
    exact (mem_transport_comp_iff (weakEquivalences A) ((equivShrink _).symm_apply_apply _).symm
      ((equivShrink _).symm_apply_apply _).symm
      (w.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target) (Q0.map _ _)).2
      (hQw (w.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target) w.2)
  · -- The components of the counit are weak equivalences.
    exact (mem_transport_iff (weakEquivalences A) ((equivShrink _).symm_apply_apply _).symm
      ((equivShrink _).symm_apply_apply _).symm (unitApp ε (originalObject S _ c))).2
      ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
        (trivialFibration_chunkCofibrantReplacementCounit K _)).2)
  · exact (mem_transport_iff (weakEquivalences A)
      ((equivShrink (bifibrantPart U).FullSubcategory).symm_apply_apply _).symm
      ((equivShrink (bifibrantPart U).FullSubcategory).symm_apply_apply _).symm
      (unitApp (chunkCofibrantReplacementCounitBifibrant K) (originalObject S _ d))).2
      ((weakEquivalence_iff _).1 ((mem_trivialFibrations_iff _).1
        (trivialFibration_chunkCofibrantReplacementCounit K (I0.obj (originalObject S _ d)))).2)

end Lemma

end

end HigherToposTheory.EnrichedModel
